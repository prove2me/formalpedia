-- Prove2me | Theorems.hex_61.hex_e1.Thm_Kyprianou_Ch05_levyIrregularCountableHitAttainedV1
-- name    : Kyprianou.Ch05.levyIrregularCountableHitAttainedV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T12:31:24.51127+00:00
-- url     : https://prove2.me/theorems/61e1d5c5-bce4-59d1-a066-1e867beee4e1
-- title:
--   Irregular countable convergent levels are attained at their finite hitting clock
-- statement:
--   Combine deterministic right-continuous attainment-or-near-hits with the strong Markov exclusion of immediate entrance from zero.
-- source:
--   Bretagnolle (1971), Lemma 4; Kyprianou (2006), Exercise 5.9

import Mathlib.Probability.Process.Stopping
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Compactness.Compact
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.levyIrregularCountableHitAttainedV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (hX : IsLevyProcess X P)
    (hF : Kyprianou.Ch03.IsCompletedNaturalFiltration P X F)
    (y : ℕ → ℝ)
    (hy : Tendsto y atTop (nhds 0))
    (hirreg : P {w | (⨅ j : ℕ, Kyprianou.Ch03.firstHittingTime X {y j} w) = 0} = 0) :
    ∀ᵐ w ∂P, let τ := ⨅ j : ℕ, Kyprianou.Ch03.firstHittingTime X {y j} w
      τ ≠ ⊤ → ∃ j, X (τ.untopD 0) w = y j := by sorry
