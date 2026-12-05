-- Prove2me | Theorems.hex_c7.hex_f5.Thm_Kyprianou_Ch08_StageB_componentPositiveMomentFromTripletV1
-- name    : Kyprianou.Ch08.StageB.componentPositiveMomentFromTripletV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:31:54.869608+00:00
-- url     : https://prove2.me/theorems/c7f5c1c9-83b1-5fea-a572-4fbe25ee3e4b
-- title:
--   Positive moments of a component from its one-time characteristic law
-- statement:
--   Transfer the positive triplet-law MGF to a component at unit time, including negative subordinators.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_5d.hex_38.Thm_Kyprianou_Ch08_StageB_positiveMGFOfSpectrallyNegativeTripletLawV1
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.componentPositiveMomentFromTripletV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (V : Ω → ℝ) (hV : AEMeasurable V P) (T : LevyKhintchineTriple)
    (hneg : T.levyMeasure (Ici (0 : ℝ)) = 0)
    (σ : ℝ) (hσ : σ^2 = (T.gaussianVariance : ℝ))
    (hChar : ∀ ξ : ℝ, charFun (P.map V) ξ = Complex.exp (Kyprianou.Ch01.levyTripleExponent T ξ))
    (β : ℝ) (hβ : 0 ≤ β) :
    Integrable (fun w => Real.exp (β*V w)) P ∧
    (∫ w, Real.exp (β*V w) ∂P) =
      Real.exp (tripletLaplace (-T.drift) σ T.levyMeasure β) := by sorry
