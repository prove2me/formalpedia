-- Prove2me | Theorems.hex_ad.hex_d2.Thm_Helfgott_majorArcs_cover_book
-- name    : Helfgott.majorArcs_cover_book
-- status  : Open
-- author  : @Barry_Wu
-- created : 2026-12-10T16:22:07.008205+00:00
-- url     : https://prove2.me/theorems/add20f2c-e8ad-55ac-81f9-0909753bfc97
-- title:
--   Real major arcs as a disjoint per-modulus arc decomposition (Helfgott 14.7 step)
-- statement:
--   For x > 0, the integral of |S_eta+(alpha,x)|^2 over (0,1] intersect the real major arcs M(8,150000;x) equals the double sum over moduli q in Qset150 of the integrals over the disjoint per-residue arcs arc 8 150000 x q b. This is the real-line arc decomposition used to assemble the per-modulus main terms into Helfgott (14.7).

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

theorem majorArcs_cover_book {x : ℝ} (hx : 0 < x) :
    (∫ α in Set.Ioc (0 : ℝ) 1 ∩ TernaryGoldbach.Helfgott.majorArcs 8 150000 x,
        ‖TernaryGoldbach.Helfgott.S TernaryGoldbach.Helfgott.etaPlus x α‖ ^ 2) =
      ∑ q ∈ Qset150,
        ∑' b : ℕ, ∫ y in arc 8 150000 x q b,
          ‖TernaryGoldbach.Helfgott.S TernaryGoldbach.Helfgott.etaPlus x y‖ ^ 2 := by sorry

end Helfgott
