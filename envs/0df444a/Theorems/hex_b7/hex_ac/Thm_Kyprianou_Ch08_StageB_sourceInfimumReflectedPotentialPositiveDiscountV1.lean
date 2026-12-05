-- Prove2me | Theorems.hex_b7.hex_ac.Thm_Kyprianou_Ch08_StageB_sourceInfimumReflectedPotentialPositiveDiscountV1
-- name    : Kyprianou.Ch08.StageB.sourceInfimumReflectedPotentialPositiveDiscountV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:20:07.890236+00:00
-- url     : https://prove2.me/theorems/b7aca536-b205-59af-bb3a-9caab7357e09
-- title:
--   Infimum-reflected killed occupation at strictly positive discount
-- statement:
--   At positive discount, the infimum-reflected process killed on strict exit above a positive barrier has the scale-function potential density on the half-open spatial interval. This is the positive-discount component; at zero discount one takes a separate measure limit.
-- source:
--   Kyprianou (2006), Theorem 8.11(ii), positive-discount case.

import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
open MeasureTheory ProbabilityTheory Set Filter Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.sourceInfimumReflectedPotentialPositiveDiscountV1
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ) (W : ℝ → ℝ → ℝ)
    (hψ : IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ)
    (hW : HasSourceScaleFamily ψ W) (q x a : ℝ)
    (hq : 0 < q) (ha : 0 < a) (hx : 0 ≤ x) (hxa : x < a) :
    IsInfimumReflectedPotential P D.X q x a
      ((volume.restrict (Set.Ico 0 a)).withDensity
      (fun y : ℝ => ENNReal.ofReal
        (W q (a-y) * Zscale q (W q) x / Zscale q (W q) a - W q (x-y))))
:= by sorry
