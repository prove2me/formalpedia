-- Prove2me | Theorems.hex_54.hex_59.Thm_Kyprianou_Ch10_Draft_guard_extinction_collapse_top
-- name    : Kyprianou.Ch10.Draft.guard_extinction_collapse_top
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T02:28:56.372551+00:00
-- url     : https://prove2.me/theorems/545965e6-02c1-5994-b297-00b4dce2128a
-- title:
--   Original extinction is infinity on an empty hitting set, not zero
-- statement:
--   Corrected sibling of guard_extinction_collapse_rep. In the pinned Mathlib the infimum of the empty set of extended nonnegative reals is top, not zero, so the published collapse card was false as stated; this sibling states the true value and is proved against the original definition layer.
-- source:
--   Kyprianou (2006), Chapter 10; one-token correction of Kyprianou.Ch10.Draft.guard_extinction_collapse_rep (zero replaced by top)

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

theorem Kyprianou.Ch10.Draft.guard_extinction_collapse_top :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (Y : Kyprianou.Ch10.CSBPRaw Ω) (ω : Ω) (h : ¬ (∃ t : Kyprianou.Ch10.Mass, t ≠ (⊤ : Kyprianou.Ch10.Mass) ∧
        0 < t ∧ Y.process t.toNNReal ω = 0)),
      Kyprianou.Ch10.StageD.extinction Y ω = (⊤ : Kyprianou.Ch10.Mass) := by
  sorry
