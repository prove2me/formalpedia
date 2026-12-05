-- Prove2me | Theorems.hex_a6.hex_15.Thm_Kyprianou_Ch08_StageB_sourceSupremumPotentialRightScaleDerivativeV1
-- name    : Kyprianou.Ch08.StageB.sourceSupremumPotentialRightScaleDerivativeV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:52:16.162044+00:00
-- url     : https://prove2.me/theorems/a6153f8a-bb99-5744-971b-462c2cf28432
-- title:
--   Right scale derivative and its zero case
-- statement:
--   Every supplied scale function has a nonnegative right derivative at positive levels. Positive discount makes it strictly positive. If it vanishes, discount and the largest root are both zero and the scale function is constant strictly above the level.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_4c.hex_c4.Thm_Kyprianou_Ch08_StageB_source_result8_2_v2
import Mathlib.Analysis.Calculus.TangentCone.Real

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

theorem Kyprianou.Ch08.StageB.sourceSupremumPotentialRightScaleDerivativeV1 (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ) (W : ℝ → ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hW : HasSourceScaleFamily ψ W) (q a : ℝ) (hq : 0 ≤ q) (ha : 0 < a) :
    HasDerivWithinAt (W q) (derivWithin (W q) (Ici a) a) (Ici a) a ∧
    0 < W q a ∧
    0 ≤ derivWithin (W q) (Ici a) a ∧
    (0 < q → 0 < derivWithin (W q) (Ici a) a) ∧
    (derivWithin (W q) (Ici a) a = 0 →
      q = 0 ∧ Phi ψ q = 0 ∧
      ∀ b c : ℝ, a < b → b ≤ c → W q b = W q c) := by sorry
