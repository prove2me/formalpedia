-- Prove2me | Theorems.hex_d0.hex_f0.Thm_originalLevyGlobalIntrinsicJumpCountMeanV1_clean2
-- name    : originalLevyGlobalIntrinsicJumpCountMeanV1_clean2
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-11T16:36:53.215656+00:00
-- url     : https://prove2.me/theorems/d0f01c3d-c3f3-57f6-9c28-5395e0ead2b4
-- title:
--   originalLevyGlobalIntrinsicJumpCountMeanV1_clean (clean re-publication, second generation)
-- statement:
--   The actual jump measure defined from the original paths has mean chronological Lebesgue measure times the original Lévy measure on every measurable set, by separated time-mark exhaustion of its positive and nonzero support. No replacement jump measure or PRM assumption is used.
-- source:
--   -- clean re-publication of originalLevyGlobalIntrinsicJumpCountMeanV1 (original proof by WillR, submission 28af2d4a-2891-4ed8-be16-70ddfa2bdbbd); the historical rows that carried the four false-as-typed children are not reproduced. -- second-generation clean re-publication of originalLevyGlobalIntrinsicJumpCountMeanV1_clean (original proof by WillR, submission 28af2d4a-2891-4ed8-be16-70ddfa2bdbbd); the historical rows that carried the false-as-typed children are not reproduced.

import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_d3.hex_0d.Def_Kyprianou_Ch04_PathJumpAndItoIntegral
import Definitions.hex_20.hex_6e.Def_Kyprianou_Ch04_PoissonCompensationSetting
import Mathlib.Topology.Instances.NNReal.Lemmas
import Theorems.hex_6c.hex_9d.Thm_ProbabilityTheory_integral_id_poissonMeasure
import Theorems.hex_b5.hex_16.Thm_ProbabilityTheory_integrable_id_poissonMeasure
import Theorems.hex_da.hex_2f.Thm_intrinsicJumpCountAEMeasurableAllPathsV1
import Theorems.hex_eb.hex_1a.Thm_originalLevyCountProfileOnBoundedWindowV1_clean2
open MeasureTheory Set
set_option autoImplicit false


open MeasureTheory ProbabilityTheory Kyprianou.Ch04 LevyStochCalc.Poisson Filter Set
open scoped ENNReal NNReal Topology

theorem originalLevyGlobalIntrinsicJumpCountMeanV1_clean2
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ)
    (b : ℝ) (sigma2 : NNReal) (ν : Measure ℝ) [SigmaFinite ν]
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hTrip : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 ν)
    (hR : ∀ w t, ContinuousWithinAt (fun s => X s w) (Ici t) t)
    (hL : ∀ w t, 0 < t → Tendsto (fun s => X s w) (𝓝[<] t)
      (𝓝 (Function.leftLim (fun s => X s w) t)))
    (hL0 : ∀ w, Function.leftLim (fun s => X s w) 0 = X 0 w)
    (hmR : ∀ w, Measurable (fun t => X t w))
    (hmL : ∀ w, Measurable (fun t => Function.leftLim (fun s => X s w) t))
    (C : Set (ℝ × ℝ)) (hC : MeasurableSet C) :
    (∫⁻ w, pathJumpMeasure X (fun t v => Function.leftLim (fun s => X s v) t) w C ∂P) =
        referenceIntensity ν C  := by sorry
