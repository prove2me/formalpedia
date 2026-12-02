-- Prove2me | Theorems.hex_7a.hex_0f.Thm_DeGiorgi_lintegral_rpow_abs_unitBallExtension_sub_le_local
-- name    : DeGiorgi.lintegral_rpow_abs_unitBallExtension_sub_le_local
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T16:07:40.93807+00:00
-- url     : https://prove2.me/theorems/7a0f2a02-7572-5931-a467-c5ecb05859d0
-- title:
--   De Giorgi: lintegral rpow abs unit Ball Extension sub le local
-- statement:
--   The De Giorgi construction uses the lintegral rpow abs unit Ball Extension sub le local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/RoughInput.lean#L672-L711
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/RoughInput.lean#L672-L711

import Definitions.hex_bf.hex_95.Def_DeGiorgi_BallExtension_Geometry
import Definitions.hex_c0.hex_6c.Def_DeGiorgi_BallExtension_RoughInput
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem DeGiorgi.lintegral_rpow_abs_unitBallExtension_sub_le_local
    {p : ℝ} (hp : 0 < p) {u v : E → ℝ} :
    ∫⁻ x, (ENNReal.ofReal |unitBallExtension (d := d) u x -
        unitBallExtension (d := d) v x|) ^ p ∂volume
      ≤ (1 + ENNReal.ofReal ((2 : ℝ) ^ (2 * d))) *
        ∫⁻ x in Metric.ball (0 : E) 1, (ENNReal.ofReal |u x - v x|) ^ p ∂volume := by sorry
