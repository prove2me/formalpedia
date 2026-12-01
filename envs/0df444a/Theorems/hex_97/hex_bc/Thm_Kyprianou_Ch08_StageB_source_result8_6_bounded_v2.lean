-- Prove2me | Theorems.hex_97.hex_bc.Thm_Kyprianou_Ch08_StageB_source_result8_6_bounded_v2
-- name    : Kyprianou.Ch08.StageB.source_result8_6_bounded_v2
-- status  : Proved
-- author  : @pageman
-- created : 2026-11-30T23:53:48.100211+00:00
-- url     : https://prove2.me/theorems/97bcc2d1-98c3-5bfe-a8bb-4bb15948d9a5
-- title:
--   Chapter 8 Lemma 8.6 bounded-variation origin case (corrected drift sign, all nonnegative discounts)
-- statement:
--   The bounded-variation half of Kyprianou's Lemma 8.6, stated with the **corrected** physical drift convention. Let the model be a spectrally negative Levy process whose triplet has bounded variation, and write
--
--   $$d \;=\; \mathrm{bvDrift}\bigl(-D.\mathrm{triplet}.\mathrm{drift},\; D.\mathrm{triplet}.\mathrm{levyMeasure}\bigr)$$
--
--   for the corrected drift (the physical drift is the negative of the triplet drift). If $d>0$, then for **every** discount $q \geq 0$ the $q$-scale function $W$ of the model takes the value
--
--   $$W(q,0) \;=\; d^{-1}\;=\; \bigl(\mathrm{bvDrift}(-D.\mathrm{triplet}.\mathrm{drift},\; D.\mathrm{triplet}.\mathrm{levyMeasure})\bigr)^{-1}.$$
--
--   This repairs the earlier platform statement `Kyprianou.Ch08.StageB.source_result8_6_bounded`, which was **disproved** because it used the uncorrected drift sign `bvDrift(D.triplet.drift, ...)`. The present twin assembles two already-proved platform results: the zero-discount bounded-variation branch `source_result8_6_zero_discount_v3_bv` (which yields $W(0,0) = d^{-1}$ and $d>0$) and the discount-invariance of the scale origin `source_scale_origin_discount_invariant` (which yields $W(q,0) = W(0,0)$ for every $q \geq 0$).
-- source:
--   Kyprianou (2006), Chapter 8 Lemma 8.6, printed p. 222. Repair twin of Kyprianou.Ch08.StageB.source_result8_6_bounded (disproved: uncorrected drift-sign convention bvDrift(D.triplet.drift, ...)); assembles Kyprianou.Ch08.StageB.source_result8_6_zero_discount_v3_bv and Kyprianou.Ch08.StageB.source_scale_origin_discount_invariant.

import Mathlib
import Definitions.hex_66.hex_c0.Def_Kyprianou_Ch08_StageCFoundation_D
set_option autoImplicit false
open MeasureTheory

namespace Kyprianou.Ch08.StageB

theorem source_result8_6_bounded_v2 :
    ∀ (Ω : Type) [mΩ : MeasurableSpace Ω]
      (P : Measure Ω) [IsProbabilityMeasure P]
      (D : SpectrallyNegativeModel Ω P) (ψ : ℝ → ℝ)
      (W : ℝ → ℝ → ℝ),
      IsLaplaceExponent (SpectrallyNegativeModel.toData P D) ψ →
      HasSourceScaleFamily ψ W →
      ∀ q : ℝ, 0 ≤ q →
        (HasBoundedVariationTriplet
          D.gaussianCoefficient D.triplet.levyMeasure →
          0 < bvDrift (-D.triplet.drift) D.triplet.levyMeasure ∧
          W q 0 = (bvDrift (-D.triplet.drift) D.triplet.levyMeasure)⁻¹) := by
  sorry

end Kyprianou.Ch08.StageB
