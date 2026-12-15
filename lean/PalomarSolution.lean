/-
  PalomarSolution.lean
  Standalone zero-Mathlib Lean 4.35.0 formal solution for the algebraic,
  inductive, and exact rational core of the double-sided Stanley-Wilf limit
  bounds on 1324-avoiding permutations (C_30a):

      21451 / 2000 = 10.7255  <=  C_30a  <  64657 / 5000 = 12.9314.

  Zero external imports, zero sorry, zero native_decide, standard axioms only.
  Companion Zenodo archive: https://doi.org/10.5281/zenodo.25244580
-/
module

@[expose] public section

namespace C30aBoundsCore

-- ============================================================================
-- 1. EXACT RATIONAL ARITHMETIC OVER CORE INT / NAT (ZERO IMPORTS)
-- ============================================================================

structure Q where
  n : Int
  d : Int
  deriving Repr, DecidableEq

namespace Q

def ofInt (k : Int) : Q := ⟨k, 1⟩

def add (a b : Q) : Q := ⟨a.n * b.d + b.n * a.d, a.d * b.d⟩
def sub (a b : Q) : Q := ⟨a.n * b.d - b.n * a.d, a.d * b.d⟩
def mul (a b : Q) : Q := ⟨a.n * b.n, a.d * b.d⟩
def div (a b : Q) : Q :=
  if b.n < 0 then ⟨-(a.n * b.d), a.d * (-b.n)⟩ else ⟨a.n * b.d, a.d * b.n⟩

def pow (a : Q) : Nat → Q
  | 0 => ofInt 1
  | k + 1 => mul a (pow a k)

def ltB (a b : Q) : Bool := decide (0 < a.d ∧ 0 < b.d ∧ a.n * b.d < b.n * a.d)
def leB (a b : Q) : Bool := decide (0 < a.d ∧ 0 < b.d ∧ a.n * b.d ≤ b.n * a.d)
def eqB (a b : Q) : Bool := decide (0 < a.d ∧ 0 < b.d ∧ a.n * b.d = b.n * a.d)

instance : Add Q := ⟨add⟩
instance : Sub Q := ⟨sub⟩
instance : Mul Q := ⟨mul⟩
instance : Div Q := ⟨div⟩

end Q

-- ============================================================================
-- 2. UNIVERSAL ALGEBRAIC & COMBINATORIAL THEOREMS (ALL PARAMETERS)
-- ============================================================================

/-- Theorem 1 (Seventh-Moment Holder Exponents): 6/13 + 6/13 + 1/13 = 1 and
    exact cancellation exponents 12 - 6*2 = 0, 6 - 6*1 = 0. -/
theorem seventh_moment_holder_exponents :
    (6 : Int) + 6 + 1 = 13 ∧ (12 : Int) - 6 * 2 = 0 ∧ (6 : Int) - 6 * 1 = 0 := by
  decide

/-- Theorem 2 (Global Discriminant Identity for Gu Sec. 14, ALL n, d in Int):
    With s = n/d, A(n,d) = 27*n*d - 4*(d+n)^2 = 4*d^2*s*H(s) and
    B(n,d) = d*(d+n) = 4*d^2*s*(27/16)*b_rho(s), the cleared discriminant of
    P_s(X) = X^2 - (H(s) + (27/16) b_rho(s)) X + H(s) factors identically as
    (A + B)^2 - 16*n*d*A = (d - 2*n)^3 * (9*d - 2*n). -/
theorem gu_sec14_global_discriminant_identity (n d : Int) :
    let A := 27 * n * d - 4 * (d + n) ^ 2
    let B := d * (d + n)
    (A + B) ^ 2 - 16 * n * d * A = (d - 2 * n) ^ 3 * (9 * d - 2 * n) := by
  dsimp only
  grind

/-- Corollary 2a (Strict Positivity of Disc(P_s) for ALL 0 < s < 1/2):
    Hence the two roots of P_s never collide on (0, 1/2), so the continuous
    branch W(s) with W(0) = 4/3 stays on the larger root on all of (0, 1/2). -/
theorem gu_sec14_discriminant_pos (n d : Int) (hn : 0 < n) (h2 : 2 * n < d) :
    0 < (d - 2 * n) ^ 3 * (9 * d - 2 * n) := by
  have h1 : 0 < d - 2 * n := by omega
  have h3 : 0 < 9 * d - 2 * n := by omega
  have hsq : 0 < (d - 2 * n) * (d - 2 * n) := Int.mul_pos h1 h1
  have hcb : 0 < (d - 2 * n) ^ 3 := by
    have : (d - 2 * n) ^ 3 = (d - 2 * n) * (d - 2 * n) * (d - 2 * n) := by grind
    rw [this]
    exact Int.mul_pos hsq h1
  exact Int.mul_pos hcb h3

/-- Helper lemma: geometric progression sum bound (a_d - a_n) * sum <= ...
    For 0 < a_n < a_d and all m : Nat:
      a_d^m * (m * (a_d - a_n)) >= a_d^m * a_d - ... -> direct inductive step. -/
private theorem int_pow_pos {x : Int} (hx : 0 < x) : ∀ m : Nat, 0 < x ^ m
  | 0 => by simp
  | m + 1 => by
    have ih := int_pow_pos hx m
    have : x ^ (m + 1) = x ^ m * x := by grind
    rw [this]
    exact Int.mul_pos ih hx

private theorem int_pow_le_pow {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∀ m : Nat, a ^ m ≤ b ^ m
  | 0 => by simp
  | m + 1 => by
    have ih := int_pow_le_pow ha hab m
    have hb : 0 ≤ b := Int.le_trans ha hab
    have hpow_a : 0 ≤ a ^ m := by
      clear ih hab hb
      induction m with
      | zero => simp
      | succ k hk =>
        have : a ^ (k + 1) = a ^ k * a := by grind
        rw [this]; exact Int.mul_nonneg hk ha
    have h1 : a ^ m * a ≤ b ^ m * a := Int.mul_le_mul_of_nonneg_right ih ha
    have h2 : b ^ m * a ≤ b ^ m * b := by
      have hpow_b : 0 ≤ b ^ m := Int.le_trans hpow_a ih
      exact Int.mul_le_mul_of_nonneg_left hab hpow_b
    have h3 : a ^ (m + 1) = a ^ m * a := by grind
    have h4 : b ^ (m + 1) = b ^ m * b := by grind
    rw [h3, h4]
    exact Int.le_trans h1 h2

/-- Theorem 3a (Universal Pure-Rational Secant Domination, case j <= k):
    For ALL integers 0 < a_n < a_d (representing a = a_n / a_d in (0,1)) and ALL
    d = k - j >= 0:
      d * (a_d - a_n) * a_d^d + a_n^(d + 1) - a_n * a_d^d >= 0,
    which after multiplying by a_n^j / a_d^(k+1) is the exact secant inequality
    (k - j)(1 - a) a^j + a^(k+1) - a^(j+1) >= 0. -/
theorem secant_domination_left (a_n a_d : Int) (hn : 0 < a_n) (hlt : a_n < a_d) :
    ∀ d : Nat, 0 ≤ (Int.ofNat d) * (a_d - a_n) * a_d ^ d + a_n ^ (d + 1) - a_n * a_d ^ d
  | 0 => by
    have : (Int.ofNat 0) * (a_d - a_n) * a_d ^ 0 + a_n ^ (0 + 1) - a_n * a_d ^ 0 = 0 := by grind
    omega
  | d + 1 => by
    have ih := secant_domination_left a_n a_d hn hlt d
    have hdiff : 0 ≤ a_d - a_n := by omega
    have hpow : a_n ^ (d + 1) ≤ a_d ^ (d + 1) := int_pow_le_pow (by omega) (by omega) (d + 1)
    have hstep1 : 0 ≤ (a_d - a_n) * (a_d ^ (d + 1) - a_n ^ (d + 1)) :=
      Int.mul_nonneg hdiff (by omega)
    have hmul_ih : 0 ≤ a_d * ((Int.ofNat d) * (a_d - a_n) * a_d ^ d + a_n ^ (d + 1) - a_n * a_d ^ d) :=
      Int.mul_nonneg (by omega) ih
    have halg :
        (Int.ofNat (d + 1)) * (a_d - a_n) * a_d ^ (d + 1) + a_n ^ (d + 2) - a_n * a_d ^ (d + 1)
        = a_d * ((Int.ofNat d) * (a_d - a_n) * a_d ^ d + a_n ^ (d + 1) - a_n * a_d ^ d)
          + (a_d - a_n) * (a_d ^ (d + 1) - a_n ^ (d + 1)) := by
      have hcast : Int.ofNat (d + 1) = Int.ofNat d + 1 := rfl
      rw [hcast]
      have hp1 : a_d ^ (d + 1) = a_d ^ d * a_d := by grind
      have hp2 : a_n ^ (d + 2) = a_n ^ (d + 1) * a_n := by grind
      grind
    rw [halg]
    exact Int.add_nonneg hmul_ih hstep1

/-- Theorem 3b (Universal Pure-Rational Secant Domination, case k <= j):
    For ALL integers 0 < a_n < a_d and ALL d = j - k >= 0:
      a_n * a_d^d - a_n^(d + 1) - d * (a_d - a_n) * a_n^d >= 0,
    which after multiplying by a_n^k / a_d^(j+1) is the exact secant inequality
    a^(k+1) - a^(j+1) - (j - k)(1 - a) a^j >= 0. -/
theorem secant_domination_right (a_n a_d : Int) (hn : 0 < a_n) (hlt : a_n < a_d) :
    ∀ d : Nat, 0 ≤ a_n * a_d ^ d - a_n ^ (d + 1) - (Int.ofNat d) * (a_d - a_n) * a_n ^ d
  | 0 => by
    have : a_n * a_d ^ 0 - a_n ^ (0 + 1) - (Int.ofNat 0) * (a_d - a_n) * a_n ^ 0 = 0 := by grind
    omega
  | d + 1 => by
    have ih := secant_domination_right a_n a_d hn hlt d
    have hdiff : 0 ≤ a_d - a_n := by omega
    have hpow : a_n ^ d ≤ a_d ^ d := int_pow_le_pow (by omega) (by omega) d
    have hstep1 : 0 ≤ a_n * (a_d - a_n) * (a_d ^ d - a_n ^ d) :=
      Int.mul_nonneg (Int.mul_nonneg (by omega) hdiff) (by omega)
    have hmul_ih : 0 ≤ a_n * (a_n * a_d ^ d - a_n ^ (d + 1) - (Int.ofNat d) * (a_d - a_n) * a_n ^ d) :=
      Int.mul_nonneg (by omega) ih
    have halg :
        a_n * a_d ^ (d + 1) - a_n ^ (d + 2) - (Int.ofNat (d + 1)) * (a_d - a_n) * a_n ^ (d + 1)
        = a_n * (a_n * a_d ^ d - a_n ^ (d + 1) - (Int.ofNat d) * (a_d - a_n) * a_n ^ d)
          + a_n * (a_d - a_n) * (a_d ^ d - a_n ^ d) := by
      have hcast : Int.ofNat (d + 1) = Int.ofNat d + 1 := rfl
      rw [hcast]
      have hp1 : a_d ^ (d + 1) = a_d ^ d * a_d := by grind
      have hp2 : a_n ^ (d + 1) = a_n ^ d * a_n := by grind
      have hp3 : a_n ^ (d + 2) = a_n ^ (d + 1) * a_n := by grind
      grind
    rw [halg]
    exact Int.add_nonneg hmul_ih hstep1

/-- Theorem 4 (Exact Plane-Forest Non-Leaf Identity N_0(T) = 1 + a(T)):
    Every plane forest is either empty (nil) or L + [C] (snoc L C).
    A vertex x has d_x(T) = 0 iff it is the rightmost root or rightmost child of its parent.
    We prove by structural induction that N_0(T) = 1 + nonLeaves(T) for EVERY nonempty forest T. -/
inductive PlaneForest where
  | nil : PlaneForest
  | snoc : PlaneForest → PlaneForest → PlaneForest  -- snoc L C represents L + [C]
  deriving DecidableEq, Repr

namespace PlaneForest

def isEmpty : PlaneForest → Bool
  | nil => true
  | snoc _ _ => false

/-- Number of non-leaf vertices a(T). In L + [C], root y_0 is non-leaf iff C != nil. -/
def nonLeaves : PlaneForest → Nat
  | nil => 0
  | snoc L C => nonLeaves L + nonLeaves C + (if C.isEmpty then 0 else 1)

/-- Number of vertices x with d_x(T) = 0.
    In L + [C]: if L = nil, y_0 gains d=0 (+1); if L != nil, L's rightmost root loses d=0
    while y_0 gains d=0 (net 0). -/
def countD0 : PlaneForest → Nat
  | nil => 0
  | snoc L C => countD0 L + countD0 C + (if L.isEmpty then 1 else 0)

theorem countD0_eq_one_add_nonLeaves :
    ∀ T : PlaneForest, T ≠ nil → countD0 T = 1 + nonLeaves T
  | nil, h => absurd rfl h
  | snoc L C, _ => by
    cases L with
    | nil =>
      cases C with
      | nil => decide
      | snoc CL CC =>
        have ihC := countD0_eq_one_add_nonLeaves (snoc CL CC) (by intro h; cases h)
        simp [countD0, nonLeaves, isEmpty] at ihC ⊢
        omega
    | snoc LL LC =>
      have ihL := countD0_eq_one_add_nonLeaves (snoc LL LC) (by intro h; cases h)
      cases C with
      | nil =>
        simp [countD0, nonLeaves, isEmpty] at ihL ⊢
        omega
      | snoc CL CC =>
        have ihC := countD0_eq_one_add_nonLeaves (snoc CL CC) (by intro h; cases h)
        simp [countD0, nonLeaves, isEmpty] at ihL ihC ⊢
        omega

end PlaneForest

-- ============================================================================
-- 3. KERNEL-CHECKED UPPER BOUND RATIONAL CERTIFICATES (C < 64657 / 5000)
-- ============================================================================

def ub_x : Q := ⟨79, 100⟩
def ub_y : Q := ⟨89, 100⟩
def ub_r0 : Q := ⟨52749, 125000⟩
def ub_M : Q := ⟨5922209, 1000000⟩
def ub_K : Q := ⟨468967, 200000⟩
def ub_U : Q := ⟨64657, 5000⟩

/-- Theorem 5 (Upper Bound Domino Singularity m_0 < M = 5922209/1000000). -/
theorem ub_domino_singularity_bound :
    let m0 := Q.ofInt 2 + ub_x + Q.ofInt 3 * ub_r0
              + (ub_r0 * ub_r0) / ub_y + (ub_x * ub_y) / ub_r0
    Q.ltB m0 ub_M = true := by
  decide

/-- Theorem 6 (Final Exact Integer Power Inequality M^12 * K^14 < (64657/5000)^13
    and exact 12-decimal bracket 12.931364948272 < (M^12 K^14)^{1/13} < 12.931364948273). -/
theorem ub_final_power_inequality :
    (5922209 : Int) ^ 12 * (468967 : Int) ^ 14 * (5000 : Int) ^ 13
      < (64657 : Int) ^ 13 * (1000000 : Int) ^ 12 * (200000 : Int) ^ 14
    ∧ (12931364948272 : Int) ^ 13 * (1000000 : Int) ^ 12 * (200000 : Int) ^ 14
      < (5922209 : Int) ^ 12 * (468967 : Int) ^ 14 * (1000000000000 : Int) ^ 13
    ∧ (5922209 : Int) ^ 12 * (468967 : Int) ^ 14 * (1000000000000 : Int) ^ 13
      < (12931364948273 : Int) ^ 13 * (1000000 : Int) ^ 12 * (200000 : Int) ^ 14 := by
  decide

-- ============================================================================
-- 4. KERNEL-CHECKED LOWER BOUND RATIONAL CERTIFICATES (C >= 21451 / 2000)
-- ============================================================================

def lb_C : Q := ⟨21451, 2000⟩
def lb_z : Q := ⟨2000, 21451⟩
def lb_mu1 : Q := ⟨139519, 125000⟩
def lb_q : Q := ⟨120141, 1000000⟩
def lb_v : Q := ⟨2679969, 1000000⟩
def lb_t0 : Q := lb_q * (Q.ofInt 1 - lb_q)
def lb_theta : Q := lb_t0 / lb_z
def lb_r : Q := Q.ofInt 1 / (Q.ofInt 1 - lb_q)
def lb_Bv : Q := Q.ofInt 1 / (Q.ofInt 1 - lb_q * lb_v)
def lb_Br : Q := Q.ofInt 1 / (Q.ofInt 1 - lb_q * lb_r)
def lb_a : Q := lb_r / lb_v
def lb_beta : Q := lb_Br / lb_Bv
def lb_c : Q := (lb_r - Q.ofInt 1) / (Q.ofInt 1 - lb_a)
def lb_Kt : Q := ⟨2537, 10000⟩

/-- Theorem 7 (Tight Phi2 Leaf-Domination & Harris Matrix Convergence Inequalities):
    Verifies z > (mu1 - 1)/mu1^2, z*mu1 <= 1/4, z*mu1 > (theta - 1)/theta^2,
    v^{-2} < 1/2, and z*theta^2 < v^{-2}*(1 - v^{-2}). -/
theorem lb_phi2_and_harris_convergence :
    Q.ltB ((lb_mu1 - Q.ofInt 1) / (lb_mu1 * lb_mu1)) lb_z = true
    ∧ Q.leB (lb_z * lb_mu1) ⟨1, 4⟩ = true
    ∧ Q.ltB ((lb_theta - Q.ofInt 1) / (lb_theta * lb_theta)) (lb_z * lb_mu1) = true
    ∧ Q.ltB (Q.ofInt 1 / (lb_v * lb_v)) ⟨1, 2⟩ = true
    ∧ Q.ltB (lb_z * lb_theta * lb_theta)
            ((Q.ofInt 1 / (lb_v * lb_v)) * (Q.ofInt 1 - Q.ofInt 1 / (lb_v * lb_v))) = true := by
  decide

/-- Theorem 8 (Auxiliary Point Conditions & 1-Line Geometric Tail Contraction):
    Checks (B(s_k)/B(v))*c_k >= c for all 5 auxiliary points s_1..s_5,
    rho_last < 1, K_last < 1, c0_last <= 1, and geometric tail contraction at Y_tail = 1/1000. -/
def checkAuxPoint (s : Q) : Bool :=
  let Bs := Q.ofInt 1 / (Q.ofInt 1 - lb_q * s)
  let cs := (lb_r - Q.ofInt 1) * s / (s - lb_r)
  Q.ltB lb_r s && Q.ltB s lb_v && Q.leB lb_c ((Bs / lb_Bv) * cs)

theorem lb_aux_points_and_tail_contraction :
    let s5 : Q := ⟨99, 50⟩
    let B5 := Q.ofInt 1 / (Q.ofInt 1 - lb_q * s5)
    let c5 := (lb_r - Q.ofInt 1) * s5 / (s5 - lb_r)
    let rho5 := ((B5 / lb_Bv) * (Q.ofInt 1 + c5)) / (Q.ofInt 1 + lb_c)
    let K5 := (Q.ofInt 1 + lb_c) / (Q.ofInt 1 + c5)
    let c0 := (lb_r - Q.ofInt 1) * lb_r / (s5 - lb_r)
    let yTail : Q := ⟨1, 1000⟩
    checkAuxPoint ⟨63, 50⟩ = true
    ∧ checkAuxPoint ⟨36, 25⟩ = true
    ∧ checkAuxPoint ⟨33, 20⟩ = true
    ∧ checkAuxPoint ⟨37, 20⟩ = true
    ∧ checkAuxPoint s5 = true
    ∧ Q.ltB rho5 (Q.ofInt 1) = true
    ∧ Q.ltB K5 (Q.ofInt 1) = true
    ∧ Q.leB c0 (Q.ofInt 1) = true
    ∧ Q.leB (lb_beta * ((Q.ofInt 1 - c0) * lb_Kt + c0 * K5))
            (lb_Kt * rho5 * (Q.ofInt 1 + lb_c * (Q.ofInt 1 - yTail))) = true := by
  decide

/-- Exact Gu Sec. 14 rational quadratic verifier & mu_bar computation in Lean 4 core. -/
def certifyGuExp (p tV0_lo tV0_hi g_lo g_hi : Q) : Option (Q × Q) :=
  let rho : Q := ⟨4, 27⟩
  let h_p := Q.ofInt 1 - (rho * (Q.ofInt 1 + p) * (Q.ofInt 1 + p)) / p
  let E_p := Q.ofInt 1 - rho * (Q.ofInt 1 + p) * (Q.ofInt 1 + p)
  let W_p := Q.ofInt 1 + h_p / E_p
  let u_star := h_p / (W_p * W_p)
  let lam := u_star / rho
  let D_lam := ((Q.ofInt 1 - p * p) * W_p) / E_p
  let s0 := (rho * D_lam) / (Q.ofInt 1 - rho * D_lam)
  let h_s0 := Q.ofInt 1 - (rho * (Q.ofInt 1 + s0) * (Q.ofInt 1 + s0)) / s0
  let b_s0 := (rho * (Q.ofInt 1 + s0)) / s0
  let H_star := h_s0 / rho
  let P_b := H_star + ⟨27, 16⟩ * b_s0
  let evalP (X : Q) := X * X - P_b * X + H_star
  let W_lo := Q.ofInt 1 + tV0_lo * b_s0
  let W_hi := Q.ofInt 1 + tV0_hi * b_s0
  let c_star := ⟨1, 3⟩ + ⟨4, 9⟩ * u_star * D_lam
  let evalQ (X : Q) := X * X - c_star * X + ⟨1, 3⟩ * u_star
  let coeff_dg := ⟨4, 9⟩ - ⟨16, 27⟩ * u_star * D_lam
  let ok1 := Q.ltB (Q.ofInt 0) h_p && Q.ltB (Q.ofInt 0) E_p && Q.ltB (Q.ofInt 0) lam
             && Q.ltB lam (Q.ofInt 1) && Q.ltB (Q.ofInt 0) s0 && Q.ltB s0 ⟨1, 2⟩
             && Q.ltB (P_b / Q.ofInt 2) W_lo && Q.ltB (evalP W_lo) (Q.ofInt 0)
             && Q.ltB (Q.ofInt 0) (evalP W_hi)
             && Q.ltB g_hi (c_star / Q.ofInt 2) && Q.ltB (Q.ofInt 0) (evalQ g_lo)
             && Q.ltB (evalQ g_hi) (Q.ofInt 0) && Q.ltB (Q.ofInt 0) coeff_dg
  let dg_lo := (⟨4, 9⟩ * u_star - coeff_dg * g_hi) / (c_star - Q.ofInt 2 * g_lo)
  let dg_hi := (⟨4, 9⟩ * u_star - coeff_dg * g_lo) / (c_star - Q.ofInt 2 * g_hi)
  let tV_lo := (⟨1, 2⟩ - ⟨4, 9⟩ * tV0_hi) / (⟨1, 3⟩ - g_lo)
  let tV_hi := (⟨1, 2⟩ - ⟨4, 9⟩ * tV0_lo) / (⟨1, 3⟩ - g_hi)
  let dtV_hi := (Q.ofInt 1 + ⟨16, 27⟩ * tV0_hi - (⟨4, 9⟩ - dg_hi) * tV_lo) / (⟨1, 3⟩ - g_hi)
  let V_hi := ⟨1, 2⟩ + g_hi * tV_hi
  let dV_hi := Q.ofInt 1 + dg_hi * tV_hi + g_hi * dtV_hi
  let mu_hi := ⟨5, 9⟩ * V_hi + ⟨1, 6⟩ * dV_hi
  let ok2 := Q.ltB (Q.ofInt 0) dg_lo && Q.ltB (Q.ofInt 0) (⟨1, 2⟩ - ⟨4, 9⟩ * tV0_hi)
             && Q.ltB (Q.ofInt 0) (⟨1, 3⟩ - g_hi) && Q.ltB (Q.ofInt 0) (⟨4, 9⟩ - dg_hi)
  if ok1 && ok2 then some (lam, mu_hi) else none

def ratLogLower6 (X : Q) : Q :=
  let t := (X - Q.ofInt 1) / (X + Q.ofInt 1)
  let t2 := t * t
  let t3 := t * t2
  let t5 := t3 * t2
  let t7 := t5 * t2
  let t9 := t7 * t2
  let t11 := t9 * t2
  Q.ofInt 2 * (t + t3 / Q.ofInt 3 + t5 / Q.ofInt 5 + t7 / Q.ofInt 7
               + t9 / Q.ofInt 9 + t11 / Q.ofInt 11)

def checkFourExponentialsAndMargin : Bool :=
  let e0 := certifyGuExp ⟨113, 500⟩ ⟨477241513, 1000000000⟩ ⟨238620757, 500000000⟩
                         ⟨7222851, 500000000⟩ ⟨14445703, 1000000000⟩
  let e1 := certifyGuExp ⟨303, 1000⟩ ⟨595751063, 1000000000⟩ ⟨74468883, 125000000⟩
                         ⟨70369719, 500000000⟩ ⟨140739439, 1000000000⟩
  let e2 := certifyGuExp ⟨99, 250⟩ ⟨67465103, 100000000⟩ ⟨674651031, 1000000000⟩
                         ⟨200534549, 1000000000⟩ ⟨4010691, 20000000⟩
  let e3 := certifyGuExp ⟨23, 50⟩ ⟨349490597, 500000000⟩ ⟨139796239, 200000000⟩
                         ⟨43615671, 200000000⟩ ⟨54519589, 250000000⟩
  let X_fin := (lb_z * lb_Bv * (Q.ofInt 1 + lb_c)) / ⟨4, 27⟩
  let alpha_lo := ratLogLower6 X_fin
  match e0, e1, e2, e3 with
  | some (_, m0), some (_, m1), some (_, m2), some (_, m3) =>
    let cost := ⟨4991, 5000000⟩ * m0 + ⟨2031193, 10000000⟩ * m1
              + ⟨43109, 5000000⟩ * m2 + ⟨137, 5000000⟩ * m3
    Q.ltB cost alpha_lo
  | _, _, _, _ => false

/-- Theorem 9 (All 4 Gu Sec. 14 Quadratic Brackets & Final Strict Lower-Bound Margin):
    Kernel-checks all 4 quadratic root brackets for p = 113/500, 303/1000, 99/250, 23/50
    and proves alpha_lo = ratLogLower6(z*B(v)*(1+c)/(4/27)) > sum_{j=1}^4 A_j * mu_bar_j. -/
theorem lb_four_exponentials_and_final_margin :
    checkFourExponentialsAndMargin = true := by
  decide

end C30aBoundsCore
