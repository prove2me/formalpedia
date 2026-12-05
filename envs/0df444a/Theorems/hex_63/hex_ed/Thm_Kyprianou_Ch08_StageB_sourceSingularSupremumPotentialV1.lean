-- Prove2me | Theorems.hex_63.hex_ed.Thm_Kyprianou_Ch08_StageB_sourceSingularSupremumPotentialV1
-- name    : Kyprianou.Ch08.StageB.sourceSingularSupremumPotentialV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T14:00:21.410806+00:00
-- url     : https://prove2.me/theorems/63edb0a0-0c00-5972-bef6-8b239704f3fd
-- title:
--   Derivative-zero supremum-reflected potential and the infinite atom
-- statement:
--   When the zero-discount scale derivative vanishes, the supremum-reflected killed potential exists, has infinite mass at zero, and is the increasing limit of the positive-discount scale potentials.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
import Theorems.hex_3b.hex_e3.Thm_Kyprianou_Ch08_StageB_sourceUpperPassageTransformV1
import Theorems.hex_a6.hex_15.Thm_Kyprianou_Ch08_StageB_sourceSupremumPotentialRightScaleDerivativeV1
import Theorems.hex_12.hex_40.Thm_Kyprianou_Ch08_StageB_sourceFlatZeroScaleForcesCommonLowerBoundV1
import Theorems.hex_a4.hex_c4.Thm_Kyprianou_Ch08_StageB_levyLowerBoundForcesNonnegativeMarginalsV1
import Theorems.hex_f9.hex_81.Thm_Kyprianou_Ch08_StageB_levyNonnegativeMarginalsGiveMonotonePathsV1
import Theorems.hex_e2.hex_9d.Thm_Kyprianou_Ch08_StageB_monotoneLevySupremumOccupationAtZeroV1
import Theorems.hex_3e.hex_88.Thm_Kyprianou_Ch08_StageB_occupationDiscountSupTendsToZeroV1
import Mathlib.Tactic.Positivity

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

theorem Kyprianou.Ch08.StageB.sourceSingularSupremumPotentialV1 (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ) (W : ℝ → ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hW : HasSourceScaleFamily ψ W) (x a : ℝ) (ha : 0 < a) (hx : 0 ≤ x) (hxa : x < a)
    (hzero : derivWithin (W 0) (Ici a) a = 0)
    (hpos : ∀ r : ℝ, 0 < r →
      IsSupremumReflectedPotential P D.X r x a (supremumReflectedScaleResolvent W r x a)) :
    ∃ U : Measure ℝ, IsSupremumReflectedPotential P D.X 0 x a U ∧ U {0} = ⊤ ∧
      ∀ B : Set ℝ, MeasurableSet B →
        U B = ⨆ n : ℕ, (supremumReflectedScaleResolvent W (1 / (((n+1 : ℕ) : ℝ))) x a) B := by sorry
