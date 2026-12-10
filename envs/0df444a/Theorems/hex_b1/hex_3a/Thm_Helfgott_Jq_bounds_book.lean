-- Prove2me | Theorems.hex_b1.hex_3a.Thm_Helfgott_Jq_bounds_book
-- name    : Helfgott.Jq_bounds_book
-- status  : Open
-- author  : @Barry_Wu
-- created : 2026-12-10T16:22:06.825399+00:00
-- url     : https://prove2.me/theorems/b13a4fa7-3dfb-546f-9dc1-259cf8d02d85
-- title:
--   Per-modulus main term for the major-arc L2 mass (Helfgott Lemma 10.3.1)
-- statement:
--   For x >= 4.9e25 and every modulus q in Qset(150000) (odd q <= 150000 or even q <= 300000), the sum over all integers b of the integral of |S_eta+(alpha,x)|^2 over the arc of b/q (arc 8 150000 x q b = Ioo(b/q - wrad, b/q + wrad) with wrad = 8*150000/(qt(q)*x)) is at least (0.63907 - 9.62e-4) * mu^2(q)/phi(q) * x - 3.6e-9 * x, where mPhi(q) = mu^2(q)/phi(q) with mu^2(q) = 1 if q is squarefree and 0 otherwise. This is the per-modulus main term of Helfgott Lemma 10.3.1. The formal statement records the lower bound conjunct.

import Mathlib
import Definitions.hex_16.hex_71.Def_Helfgott_EtaSqLogCore
open MeasureTheory Set
open scoped BigOperators Classical

namespace Helfgott

noncomputable def mPhi (q : ℕ) : ℝ := (if Squarefree q then (1 : ℝ) else 0) / (Nat.totient q : ℝ)
noncomputable def qt (q : ℕ) : ℕ := if Even q then q else 2 * q
noncomputable def wrad (δ₀ R x : ℝ) (q : ℕ) : ℝ := δ₀ * R / (qt q * x)
noncomputable def arc (δ₀ R x : ℝ) (q b : ℕ) : Set ℝ :=
  Set.Ioo ((b : ℝ) / q - wrad δ₀ R x q) ((b : ℝ) / q + wrad δ₀ R x q)

/-- Qset 150000 的展开：奇数 q ≤ 150000 与偶数 q ≤ 300000（= Qset r₀, r₀=150000）。 -/
noncomputable def Qset150 : Finset ℕ :=
  (Finset.Icc (1 : ℕ) 150000).filter (fun q => Odd q) ∪
    (Finset.Icc (1 : ℕ) 300000).filter (fun q => Even q)

theorem Jq_bounds_book {x : ℝ} (hx : (49 : ℝ) * 10 ^ 25 ≤ x) {q : ℕ}
    (hq : q ∈ Qset150) :
    0.63907 * mPhi q * x - 9.62e-4 * mPhi q * x - 3.6e-9 * x ≤
      ∑' b : ℕ, ∫ y in arc 8 150000 x q b,
        ‖TernaryGoldbach.Helfgott.S TernaryGoldbach.Helfgott.etaPlus x y‖ ^ 2 := by sorry

end Helfgott
