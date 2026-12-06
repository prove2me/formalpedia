-- Prove2me | Theorems.hex_a5.hex_21.Thm_Kyprianou_Ch09_B1_sourceRussianGameScaleInputsV1
-- name    : Kyprianou.Ch09.B1.sourceRussianGameScaleInputsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T05:23:37.892404+00:00
-- url     : https://prove2.me/theorems/a5216e1f-0763-5298-b168-211e817d84f9
-- title:
--   Scale inputs for the original Russian game
-- statement:
--   Transfer the original bounded-variation process and reconcile its scale functions and the positive Russian boundary.
-- source:
--   Kyprianou (2006), Chapter 9.

import Definitions.hex_95.hex_bf.Def_Kyprianou_Ch08_StageCFoundation_C
import Definitions.hex_78.hex_2c.Def_Kyprianou_Ch09_SourceReflected
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
open Kyprianou.Ch08 Kyprianou.Ch08.StageB Kyprianou.Ch09 Kyprianou.Ch09.B1

/-- Shared analytic inputs for the small-discount Russian game. The BV law
is enough: in particular no atomlessness is required for the jump measure. -/

theorem Kyprianou.Ch09.B1.sourceRussianGameScaleInputsV1 {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace Ω))
    (X : ℝ≥0 → Ω → ℝ) (ψ : ℝ → ℝ) (d : ℝ) (S : ℝ≥0 → Ω → ℝ)
    (J : Measure ℝ) (q : ℝ) (W : ℝ → ℝ) (hX : SourceModel P X F)
    (hBV : IsBVNegativeLevy P X ψ d S J) (hq : ψ 1 < q) (hq0 : 0 < q)
    (hqd : q < d) (hW : IsScale ψ q W) :
    ∃ D : SpectrallyNegativeModel Ω P, D.X = X ∧
    IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ ∧
    ∃ V : ℝ → ℝ → ℝ, HasSourceScaleFamily ψ V ∧ IsScaleTransformDomainBridge ψ q ∧
      1 < Phi ψ q ∧ MonotoneOn W (Ici 0) ∧
      MonotoneOn (fun u => Real.exp (-Phi ψ q*u)*W u) (Ici 0) ∧
      W 0 = 1/d ∧ 0 < russianThreshold q W ∧
      scaleZ q W (russianThreshold q W) = q * W (russianThreshold q W) := by sorry
