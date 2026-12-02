-- Prove2me | Theorems.hex_9c.hex_a9.Thm_DeGiorgi_unitBallExtension_sub
-- name    : DeGiorgi.unitBallExtension_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:57:07.005235+00:00
-- url     : https://prove2.me/theorems/9ca9cd84-b8d4-538b-a82f-5106f99cf579
-- title:
--   De Giorgi: unit Ball Extension sub
-- statement:
--   The De Giorgi construction uses the unit Ball Extension sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/Core.lean#L52-L56
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/BallExtension/Core.lean#L52-L56

import Definitions.hex_5e.hex_1c.Def_DeGiorgi_SobolevSpace
import Definitions.hex_30.hex_6c.Def_DeGiorgi_UnitBallApproximation
import Definitions.hex_92.hex_e0.Def_DeGiorgi_BallExtension_Core
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Topology Set Function Matrix
open scoped ENNReal NNReal RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
omit [NeZero d]

theorem DeGiorgi.unitBallExtension_sub (u v : E → ℝ) :
    unitBallExtension (d := d) (fun x => u x - v x) =
      fun x => unitBallExtension (d := d) u x - unitBallExtension (d := d) v x := by sorry
