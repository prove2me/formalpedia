-- Prove2me | Theorems.hex_ca.hex_20.Thm_DeGiorgi_lintegral_rpow_norm_eq_eLpNorm_pow
-- name    : DeGiorgi.lintegral_rpow_norm_eq_eLpNorm_pow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T16:07:34.317793+00:00
-- url     : https://prove2.me/theorems/ca20cae7-c668-5abd-b675-5078b0674710
-- title:
--   De Giorgi: lintegral rpow norm eq e Lp Norm pow
-- statement:
--   The De Giorgi construction uses the lintegral rpow norm eq e Lp Norm pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/RoughInput.lean#L608-L629
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/RoughInput.lean#L608-L629

import Definitions.hex_bf.hex_95.Def_DeGiorgi_BallExtension_Geometry
import Definitions.hex_c0.hex_6c.Def_DeGiorgi_BallExtension_RoughInput
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem DeGiorgi.lintegral_rpow_norm_eq_eLpNorm_pow
    {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    [MeasurableSpace F] [BorelSpace F] {μ : Measure α}
    {p : ℝ} (hp : 0 < p) {f : α → F} :
    ∫⁻ x, (ENNReal.ofReal ‖f x‖) ^ p ∂μ = eLpNorm f (ENNReal.ofReal p) μ ^ p := by sorry
