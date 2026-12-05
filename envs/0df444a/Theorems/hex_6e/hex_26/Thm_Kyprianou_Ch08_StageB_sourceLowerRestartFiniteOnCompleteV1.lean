-- Prove2me | Theorems.hex_6e.hex_26.Thm_Kyprianou_Ch08_StageB_sourceLowerRestartFiniteOnCompleteV1
-- name    : Kyprianou.Ch08.StageB.sourceLowerRestartFiniteOnCompleteV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:40:08.922922+00:00
-- url     : https://prove2.me/theorems/6e266a11-1760-55dd-9e37-49999dd82c73
-- title:
--   Finite lower-before-upper reflected restart on a complete source space
-- statement:
--   For the spectrally negative source on a complete probability space, the exact finite lower-before-upper restart payoff, its stopped weight, and the reflected reset payoff are integrable. The finite restart expectation is the stopped weight expectation times the reset payoff expectation.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_f5.hex_69.Thm_Kyprianou_Ch08_StageB_sourceCompletedNaturalGOUFiltrationV1
import Theorems.hex_c4.hex_28.Thm_Kyprianou_Ch03_completedNaturalLevyFiltrationRightContinuous
import Theorems.hex_23.hex_96.Thm_Kyprianou_Ch08_StageB_strictPassageStoppingTimeWithPastNullSetsV1
import Theorems.hex_31.hex_c4.Thm_Kyprianou_Ch08_StageB_reflectedInfStrictClockCountablePairsV1
import Theorems.hex_9a.hex_75.Thm_Kyprianou_Ch08_StageB_levyRestartBoundedStoppedRewardV1
import Theorems.hex_a9.hex_2c.Thm_Kyprianou_Ch01_cadlag_runningSup_bddAbove
import Mathlib.MeasureTheory.Constructions.BorelSpace.WithTop
import Mathlib.Probability.Process.Stopping
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped Classical NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.sourceLowerRestartFiniteOnCompleteV1 (Ω : Type) [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [P.IsComplete]
    (D : SpectrallyNegativeModel Ω P)
    (q x a ε b : ℝ) (n : ℕ) (hq : 0 ≤ q) (ha : 0 < a) :
    let u := tauPlus (shifted D.X (x+ε)) (b+ε)
    let v := tauMinus (shifted D.X (x+ε)) 0
    let r : Ω → ℝ≥0 := fun ω => match v ω with
      | ⊤ => 0
      | (s : ℝ≥0) => s
    let lowerN := fun ω =>
      if v ω < u ω ∧ v ω ≤ n then
        discountedAt q (v ω) * discountedAt q (reflectedInfExit
          (fun t w => D.X (r ω+t) w - D.X (r ω) w) 0 a ω)
      else 0
    let weightN := fun ω =>
      if v ω < u ω ∧ v ω ≤ n then discountedAt q (v ω) else 0
    let reward := fun ω => discountedAt q (reflectedInfExit D.X 0 a ω)
    Integrable lowerN P ∧ Integrable weightN P ∧ Integrable reward P ∧
      (∫ ω, lowerN ω ∂P) = (∫ ω, weightN ω ∂P) * (∫ ω, reward ω ∂P) := by sorry
