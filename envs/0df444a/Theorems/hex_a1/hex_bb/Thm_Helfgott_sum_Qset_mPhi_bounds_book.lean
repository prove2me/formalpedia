-- Prove2me | Theorems.hex_a1.hex_bb.Thm_Helfgott_sum_Qset_mPhi_bounds_book
-- name    : Helfgott.sum_Qset_mPhi_bounds_book
-- status  : Disproved
-- author  : @Barry_Wu
-- created : 2026-12-10T13:44:43.766435+00:00
-- url     : https://prove2.me/theorems/a1bbcb14-5e6e-5394-8248-42b4962a0a20
-- title:
--   Numerical evaluation of the visible density sum (Helfgott 14.7 input)
-- statement:
--   The sum of mu^2(q)/phi(q) over the moduli of the major arcs of height 150000, counting odd q <= 150000 and even q <= 300000, lies in [13.597558, 13.59756]. This is the numerical input sum_Qset_mPhi = 2 * 6.798779... of Helfgott (14.7), evaluated in the reference implementation SumMuPhi.lean.

import Mathlib
import Definitions.hex_16.hex_71.Def_Helfgott_EtaSqLogCore
open MeasureTheory Set
open scoped BigOperators Classical

namespace Helfgott

/-- Numerical bound on the visible density sum: `Σ_{q ≤ 150000, odd} μ²(q)/φ(q) +
    Σ_{q ≤ 300000, even} μ²(q)/φ(q) ∈ [13.597558, 13.59756]` (L2Major.lean
    sum_Qset_mPhi_bounds; the book value is 2 · 6.798779…). -/
theorem sum_Qset_mPhi_bounds_book :
    (13.597558 : ℝ) ≤
      ∑ q ∈ Finset.Icc 1 300000,
        (if q.Prime ∨ 1 ≤ q then (1 : ℝ) else 0) * 1 / (Nat.totient q : ℝ) ∧
      ∑ q ∈ Finset.Icc 1 300000,
        (if q.Prime ∨ 1 ≤ q then (1 : ℝ) else 0) * 1 / (Nat.totient q : ℝ) ≤
      (13.59756 : ℝ) := by sorry

end Helfgott
