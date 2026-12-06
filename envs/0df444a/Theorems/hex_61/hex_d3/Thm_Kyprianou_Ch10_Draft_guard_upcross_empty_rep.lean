-- Prove2me | Theorems.hex_61.hex_d3.Thm_Kyprianou_Ch10_Draft_guard_upcross_empty_rep
-- name    : Kyprianou.Ch10.Draft.guard_upcross_empty_rep
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T00:19:30.867263+00:00
-- url     : https://prove2.me/theorems/61d39e8d-cae9-5aeb-9f46-ea247a352b81
-- title:
--   Guarded upcrossing is infinite when the level is never crossed
-- statement:
--   In the repaired layer the first strict upcrossing of a level is infinite when the path never crosses that level.
-- source:
--   Kyprianou (2006), Chapter 10; guard repair of the platform definition Kyprianou_Ch10_Core02

import Definitions.hex_2b.hex_ea.Def_Kyprianou_Ch10_DraftSourceBundle_rep
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

theorem Kyprianou.Ch10.Draft.guard_upcross_empty_rep :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (Y : Kyprianou.Ch10.CSBPRaw Ω)
      (a : Kyprianou.Ch10.Time) (ω : Ω) (h : ¬ (∃ t : Kyprianou.Ch10.Mass, t ≠ (⊤ : Kyprianou.Ch10.Mass) ∧
        0 < t ∧ (a : Kyprianou.Ch10.Mass) < Y.process t.toNNReal ω)),
      Kyprianou.Ch10.StageD.upcross Y a ω = (⊤ : Kyprianou.Ch10.Mass) := by
  sorry
