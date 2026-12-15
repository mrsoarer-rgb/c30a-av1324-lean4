/-
  PalomarChallenge.lean
  Standalone zero-import Lean 4.35.0 statement file for C_30a (Av(1324)
  Stanley-Wilf limit double-sided bounds: 21451/2000 <= C_30a < 64657/5000).
  Every definition and theorem signature matches PalomarSolution.lean exactly.
-/
module

@[expose] public section

namespace C30aBoundsCore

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

/-- Theorem 1 (Seventh-Moment Holder Exponents). -/
theorem seventh_moment_holder_exponents :
    (6 : Int) + 6 + 1 = 13 ∧ (12 : Int) - 6 * 2 = 0 ∧ (6 : Int) - 6 * 1 = 0 := by
  sorry

/-- Theorem 2 (Global Discriminant Identity for Gu Sec. 14). -/
theorem gu_sec14_global_discriminant_identity (n d : Int) :
    let A := 27 * n * d - 4 * (d + n) ^ 2
    let B := d * (d + n)
    (A + B) ^ 2 - 16 * n * d * A = (d - 2 * n) ^ 3 * (9 * d - 2 * n) := by
  sorry

/-- Corollary 2a (Strict Positivity of Disc(P_s) for ALL 0 < s < 1/2). -/
theorem gu_sec14_discriminant_pos (n d : Int) (hn : 0 < n) (h2 : 2 * n < d) :
    0 < (d - 2 * n) ^ 3 * (9 * d - 2 * n) := by
  sorry

/-- Theorem 3a (Universal Pure-Rational Secant Domination, case j <= k). -/
theorem secant_domination_left (a_n a_d : Int) (hn : 0 < a_n) (hlt : a_n < a_d) :
    ∀ d : Nat, 0 ≤ (Int.ofNat d) * (a_d - a_n) * a_d ^ d + a_n ^ (d + 1) - a_n * a_d ^ d := by
  sorry

/-- Theorem 3b (Universal Pure-Rational Secant Domination, case k <= j). -/
theorem secant_domination_right (a_n a_d : Int) (hn : 0 < a_n) (hlt : a_n < a_d) :
    ∀ d : Nat, 0 ≤ a_n * a_d ^ d - a_n ^ (d + 1) - (Int.ofNat d) * (a_d - a_n) * a_n ^ d := by
  sorry

/-- Theorem 4 (Exact Plane-Forest Non-Leaf Identity N_0(T) = 1 + a(T)). -/
inductive PlaneForest where
  | nil : PlaneForest
  | snoc : PlaneForest → PlaneForest → PlaneForest
  deriving DecidableEq, Repr

namespace PlaneForest

def isEmpty : PlaneForest → Bool
  | nil => true
  | snoc _ _ => false

def nonLeaves : PlaneForest → Nat
  | nil => 0
  | snoc L C => nonLeaves L + nonLeaves C + (if C.isEmpty then 0 else 1)

def countD0 : PlaneForest → Nat
  | nil => 0
  | snoc L C => countD0 L + countD0 C + (if L.isEmpty then 1 else 0)

theorem countD0_eq_one_add_nonLeaves :
    ∀ T : PlaneForest, T ≠ nil → countD0 T = 1 + nonLeaves T := by
  sorry

end PlaneForest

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
  sorry

/-- Theorem 6 (Final Exact Integer Power Inequality M^12 * K^14 < (64657/5000)^13). -/
theorem ub_final_power_inequality :
    (5922209 : Int) ^ 12 * (468967 : Int) ^ 14 * (5000 : Int) ^ 13
      < (64657 : Int) ^ 13 * (1000000 : Int) ^ 12 * (200000 : Int) ^ 14
    ∧ (12931364948272 : Int) ^ 13 * (1000000 : Int) ^ 12 * (200000 : Int) ^ 14
      < (5922209 : Int) ^ 12 * (468967 : Int) ^ 14 * (1000000000000 : Int) ^ 13
    ∧ (5922209 : Int) ^ 12 * (468967 : Int) ^ 14 * (1000000000000 : Int) ^ 13
      < (12931364948273 : Int) ^ 13 * (1000000 : Int) ^ 12 * (200000 : Int) ^ 14 := by
  sorry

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

/-- Theorem 7 (Tight Phi2 Leaf-Domination & Harris Matrix Convergence Inequalities). -/
theorem lb_phi2_and_harris_convergence :
    Q.ltB ((lb_mu1 - Q.ofInt 1) / (lb_mu1 * lb_mu1)) lb_z = true
    ∧ Q.leB (lb_z * lb_mu1) ⟨1, 4⟩ = true
    ∧ Q.ltB ((lb_theta - Q.ofInt 1) / (lb_theta * lb_theta)) (lb_z * lb_mu1) = true
    ∧ Q.ltB (Q.ofInt 1 / (lb_v * lb_v)) ⟨1, 2⟩ = true
    ∧ Q.ltB (lb_z * lb_theta * lb_theta)
            ((Q.ofInt 1 / (lb_v * lb_v)) * (Q.ofInt 1 - Q.ofInt 1 / (lb_v * lb_v))) = true := by
  sorry

def checkAuxPoint (s : Q) : Bool :=
  let Bs := Q.ofInt 1 / (Q.ofInt 1 - lb_q * s)
  let cs := (lb_r - Q.ofInt 1) * s / (s - lb_r)
  Q.ltB lb_r s && Q.ltB s lb_v && Q.leB lb_c ((Bs / lb_Bv) * cs)

/-- Theorem 8 (Auxiliary Point Conditions & 1-Line Geometric Tail Contraction). -/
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
  sorry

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

/-- Theorem 9 (All 4 Gu Sec. 14 Quadratic Brackets & Final Strict Lower-Bound Margin). -/
theorem lb_four_exponentials_and_final_margin :
    checkFourExponentialsAndMargin = true := by
  sorry

end C30aBoundsCore
