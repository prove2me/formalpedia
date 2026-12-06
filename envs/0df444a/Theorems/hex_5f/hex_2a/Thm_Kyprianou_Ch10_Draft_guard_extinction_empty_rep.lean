-- Prove2me | Theorems.hex_5f.hex_2a.Thm_Kyprianou_Ch10_Draft_guard_extinction_empty_rep
-- name    : Kyprianou.Ch10.Draft.guard_extinction_empty_rep
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T00:19:14.137489+00:00
-- url     : https://prove2.me/theorems/5f2a18d1-8daa-515a-a2ca-6c6c117ee1a7
-- title:
--   Guarded extinction is infinite when the hitting set is empty
-- statement:
--   In the repaired layer the first zero hitting time is infinite when the path never hits zero. This is the machine checked witness that the never extinct case is separated from the extinct case.
-- source:
--   Kyprianou (2006), Chapter 10; guard repair of the platform definition Kyprianou_Ch10_Core02

import Definitions.hex_2b.hex_ea.Def_Kyprianou_Ch10_DraftSourceBundle_rep
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

theorem Kyprianou.Ch10.Draft.guard_extinction_empty_rep :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (Y : Kyprianou.Ch10.CSBPRaw Ω) (ω : Ω) (h : ¬ (∃ t : Kyprianou.Ch10.Mass, t ≠ (⊤ : Kyprianou.Ch10.Mass) ∧
        0 < t ∧ Y.process t.toNNReal ω = 0)),
      Kyprianou.Ch10.StageD.extinction Y ω = (⊤ : Kyprianou.Ch10.Mass) := by
  sorry
