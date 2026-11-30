-- Prove2me | Theorems.hex_5b.hex_c4.Thm_Kyprianou_Ch06_meshSignedProbabilityLaws
-- name    : Kyprianou.Ch06.meshSignedProbabilityLaws
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T15:47:44.036277+00:00
-- url     : https://prove2.me/theorems/5bc486ac-8b4d-5232-813b-74dab2ce49e0
-- title:
--   Geometric mesh signed probability laws
-- statement:
--   Uniformly sampled Levy walks on explicit independent geometric product spaces have both signed persistence transforms and deterministic-time comparison bounds.
-- source:
--   Kyprianou (2006), Exercise 6.8

import Mathlib.Probability.Distributions.Geometric
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Theorems.hex_c5.hex_b8.Thm_Kyprianou_Ch06_geometricCountSurvivalWithInfinity
import Mathlib.MeasureTheory.Function.Floor
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_be.hex_65.Thm_Kyprianou_Ch06_levyUniformMeshIIDIncrements
import Theorems.hex_2b.hex_72.Thm_Kyprianou_Ch06_discreteGeometricSignPersistence
import Mathlib.Probability.Distributions.Geometric
open MeasureTheory ProbabilityTheory Set Filter Kyprianou.Ch06
open scoped ENNReal NNReal BigOperators
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem meshSignedProbabilityLaws {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (B : Set Real) (hB : B=Ioi 0 ∨ B=Ici 0) :
    ∃ T : NNReal → ENNReal,
      (∀ h, T h≤1) ∧
      (∀ h : NNReal, 0<h →
        (T h).toReal =
          Real.exp (-(∑' n : Nat, (Real.exp (-(h:Real)))^(n+1)/(n+1:Real)*
            (P {w | X (((n+1:Nat):NNReal)*h) w∈B}).toReal))) ∧
      (∀ h d : NNReal, 0<h → 0<d →
        let A : Set Omega := {w | ∀ j : Nat, 0<j → (j:NNReal)*h<d → X ((j:NNReal)*h) w∉B}
        P A * ENNReal.ofReal (1-Real.exp (-(d:Real))) ≤ T h ∧
        T h ≤ P A + ENNReal.ofReal (1-Real.exp (-(d:Real)-(h:Real)))) := by
  sorry
end Kyprianou.Ch06
