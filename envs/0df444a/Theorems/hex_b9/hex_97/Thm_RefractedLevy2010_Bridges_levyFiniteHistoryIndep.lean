-- Prove2me | Theorems.hex_b9.hex_97.Thm_RefractedLevy2010_Bridges_levyFiniteHistoryIndep
-- name    : RefractedLevy2010.Bridges.levyFiniteHistoryIndep
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T15:21:10.59551+00:00
-- url     : https://prove2.me/theorems/b9979c97-177a-55fa-8d7a-8d167168df51
-- title:
--   A Lévy increment is independent of any finite observed past grid
-- statement:
--   A Lévy increment is independent of any finite observed past grid.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal BigOperators
noncomputable section

theorem RefractedLevy2010.Bridges.levyFiniteHistoryIndep {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hm : ∀ a,Measurable (X a))
    (n : ℕ) (e : Fin (n+1) → ℝ≥0) (he : Monotone e) (h0 : e 0=0)
    (t : ℝ≥0) (ht : e (Fin.last n) ≤ t) :
    Indep (⨆ i, MeasurableSpace.comap (X (e i)) inferInstance)
      (MeasurableSpace.comap (increment X (e (Fin.last n)) t) inferInstance) P  := by sorry
