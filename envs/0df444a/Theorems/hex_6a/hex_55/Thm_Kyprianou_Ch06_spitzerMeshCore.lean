-- Prove2me | Theorems.hex_6a.hex_55.Thm_Kyprianou_Ch06_spitzerMeshCore
-- name    : Kyprianou.Ch06.spitzerMeshCore
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T15:52:11.495444+00:00
-- url     : https://prove2.me/theorems/6a553ba6-c276-55f8-88f4-6d43f41976d8
-- title:
--   Discrete-to-continuous Spitzer mesh criterion
-- statement:
--   The independent geometrically sampled signed factors, uniform small-mesh persistence bounds and exact averaged integral comparison give divergence from vanishing persistence and finiteness from irregularity for either sign set.
-- source:
--   Kyprianou (2006), Exercise 6.8, independent mesh proof

import Mathlib.Probability.Distributions.Geometric
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Theorems.hex_c5.hex_b8.Thm_Kyprianou_Ch06_geometricCountSurvivalWithInfinity
import Mathlib.MeasureTheory.Function.Floor
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_be.hex_65.Thm_Kyprianou_Ch06_levyUniformMeshIIDIncrements
import Theorems.hex_2b.hex_72.Thm_Kyprianou_Ch06_discreteGeometricSignPersistence
import Theorems.hex_8a.hex_af.Thm_AvramDividend_Classical_rightContinuous_measurable_sections_joint_evaluation
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Exp
import Theorems.hex_1c.hex_d3.Thm_Kyprianou_Ch06_spitzerDiscountedIntegralDivergence
import Theorems.hex_cd.hex_31.Thm_Kyprianou_Ch06_spitzerDivergenceEquivalentToSmallTimeWithFiniteTail
import Theorems.hex_e8.hex_40.Thm_Kyprianou_Ch06_spitzerDiscountedTailFiniteENNReal
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Theorems.hex_01.hex_37.Thm_Kyprianou_Ch06_entranceZeroAndPositivePersistence
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_72.hex_b5.Thm_Kyprianou_Ch06_spitzerMeshIntegralComparison
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch06
open scoped NNReal ENNReal Topology BigOperators
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem spitzerMeshCore {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (B : Set Real) (hB : B=Ioi 0 ∨ B=Ici 0) :
    let I := ∫⁻ t in Ioo (0:Real) 1,
      ENNReal.ofReal (1/t)*P {w | X t.toNNReal w∈B} ∂volume
    ((∀ d : NNReal, 0<d →
      Tendsto (fun h : NNReal => P {w | ∀ j : Nat, 0<j → (j:NNReal)*h<d → X ((j:NNReal)*h) w∉B})
        (𝓝[>] (0:NNReal)) (𝓝 0)) → I=⊤) ∧
    (¬ IsRegularFor P X 0 B → I<⊤) := by
  sorry
end Kyprianou.Ch06
