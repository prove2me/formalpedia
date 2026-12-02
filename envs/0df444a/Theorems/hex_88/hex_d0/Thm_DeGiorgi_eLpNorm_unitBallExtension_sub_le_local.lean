-- Prove2me | Theorems.hex_88.hex_d0.Thm_DeGiorgi_eLpNorm_unitBallExtension_sub_le_local
-- name    : DeGiorgi.eLpNorm_unitBallExtension_sub_le_local
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T16:08:52.330912+00:00
-- url     : https://prove2.me/theorems/88d09ab5-be0c-50b3-a619-398ddc3af2b2
-- title:
--   De Giorgi: e Lp Norm unit Ball Extension sub le local
-- statement:
--   The De Giorgi construction uses the e Lp Norm unit Ball Extension sub le local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/RoughInput.lean#L728-L776
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/RoughInput.lean#L728-L776

import Definitions.hex_bf.hex_95.Def_DeGiorgi_BallExtension_Geometry
import Definitions.hex_c0.hex_6c.Def_DeGiorgi_BallExtension_RoughInput
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem DeGiorgi.eLpNorm_unitBallExtension_sub_le_local
    {p : ℝ} (hp : 1 < p) {u v : E → ℝ} :
    eLpNorm (fun x => unitBallExtension (d := d) u x - unitBallExtension (d := d) v x)
      (ENNReal.ofReal p) volume
      ≤
    (1 + ENNReal.ofReal ((2 : ℝ) ^ (2 * d))) ^ (1 / p) *
      eLpNorm (fun x => u x - v x) (ENNReal.ofReal p)
        (volume.restrict (Metric.ball (0 : E) 1)) := by sorry
