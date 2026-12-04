-- Prove2me | Theorems.hex_81.hex_40.Thm_originalLevyFiniteSeparatedRegionCountMeanV1
-- name    : originalLevyFiniteSeparatedRegionCountMeanV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T14:59:04.080501+00:00
-- url     : https://prove2.me/theorems/81401a3b-322a-553d-b9b0-1412396703b6
-- title:
--   Original Lévy finite separated region jump count has its Lévy first mean
-- statement:
--   Transfer a singleton count profile to the canonical Poisson model and integrate its Poisson marginal, also covering infinite intensity.

import Theorems.hex_6c.hex_9d.Thm_ProbabilityTheory_integral_id_poissonMeasure
import Theorems.hex_b5.hex_16.Thm_ProbabilityTheory_integrable_id_poissonMeasure
import Theorems.hex_da.hex_2f.Thm_intrinsicJumpCountAEMeasurableAllPathsV1
import Theorems.hex_07.hex_0f.Thm_originalLevyCountProfileOnBoundedWindowV1
open MeasureTheory ProbabilityTheory Kyprianou.Ch04 LevyStochCalc.Poisson Filter Set
open scoped ENNReal NNReal Topology
set_option autoImplicit false
set_option linter.style.haveILetI false

theorem originalLevyFiniteSeparatedRegionCountMeanV1
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : NNReal → Ω → ℝ)
    (b : ℝ) (sigma2 : NNReal) (ν : Measure ℝ) [SigmaFinite ν]
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hTrip : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 ν)
    (hR : ∀ w t, ContinuousWithinAt (fun s => X s w) (Ici t) t)
    (hL : ∀ w t, 0 < t → Tendsto (fun s => X s w) (𝓝[<] t)
      (𝓝 (Function.leftLim (fun s => X s w) t)))
    (hL0 : ∀ w, Function.leftLim (fun s => X s w) 0 = X 0 w)
    (T : NNReal) (S : Set ℝ) (hS : MeasurableSet S)
    (hSep : ∃ a : ℝ, 0 < a ∧ S ⊆ {z : ℝ | a < |z|})
    (B : Set (ℝ × ℝ)) (hB : MeasurableSet B) (hSub : B ⊆ Ioc (0 : ℝ) (T : ℝ) ×ˢ S) :
    (∫⁻ w, pathJumpMeasure X (fun t v => Function.leftLim (fun s => X s v) t) w B ∂P) =
        referenceIntensity ν B  := by sorry
