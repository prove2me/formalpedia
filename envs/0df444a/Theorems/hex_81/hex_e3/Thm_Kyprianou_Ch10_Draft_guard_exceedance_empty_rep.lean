-- Prove2me | Theorems.hex_81.hex_e3.Thm_Kyprianou_Ch10_Draft_guard_exceedance_empty_rep
-- name    : Kyprianou.Ch10.Draft.guard_exceedance_empty_rep
-- status  : Open
-- author  : @pageman
-- created : 2026-12-06T00:12:32.931857+00:00
-- url     : https://prove2.me/theorems/81e3d3be-f3ba-5bb4-9c4e-98332841f57a
-- title:
--   Published right inverse is zero when the mechanism is never exceeded
-- statement:
--   In the published Chapter 10 layer the right inverse of a mechanism that never reaches the level q is zero rather than infinite, because the infimum of the empty set is the bottom element. This is the falsification witness for the transform obligations 10.9 and Exercise 10.2.
-- source:
--   Kyprianou (2006), Chapter 10; falsification witness for the platform definition Kyprianou_Ch10_Core02

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

theorem Kyprianou.Ch10.Draft.guard_exceedance_empty_rep :
    ∀ (psi : Kyprianou.Ch10.Time → ℝ) (q : Kyprianou.Ch10.Time),
      q ≠ 0 →
      ({theta : Kyprianou.Ch10.Time | (q : ℝ) ≤ psi theta} = ∅) →
      Kyprianou.Ch10.Progeny.rightInverse psi q = (0 : Kyprianou.Ch10.Mass) := by
  sorry
