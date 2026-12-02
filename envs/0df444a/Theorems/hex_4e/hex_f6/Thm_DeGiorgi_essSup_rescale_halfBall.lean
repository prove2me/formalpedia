-- Prove2me | Theorems.hex_4e.hex_f6.Thm_DeGiorgi_essSup_rescale_halfBall
-- name    : DeGiorgi.essSup_rescale_halfBall
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:25:44.2286+00:00
-- url     : https://prove2.me/theorems/4ef6db99-42d9-5126-9068-dc31d7df8a4b
-- title:
--   De Giorgi: ess Sup rescale half Ball
-- statement:
--   The De Giorgi construction uses the ess Sup rescale half Ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Localization.lean#L140-L174
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Localization.lean#L140-L174

import Definitions.hex_57.hex_90.Def_DeGiorgi_BallScaling
import Definitions.hex_ce.hex_77.Def_DeGiorgi_BallExtension
import Definitions.hex_9f.hex_67.Def_DeGiorgi_PositivePart
import Definitions.hex_19.hex_f3.Def_DeGiorgi_Localization
set_option autoImplicit false
noncomputable section
open MeasureTheory
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
omit [NeZero d]
set_option maxHeartbeats 5000000

theorem DeGiorgi.essSup_rescale_halfBall
    {x₀ : E} {R : ℝ} (hR : 0 < R) {u : E → ℝ} :
    essSup (fun z : E => u (x₀ + R • z))
        (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))) =
      essSup u (volume.restrict (Metric.ball x₀ (R / 2 : ℝ))) := by sorry
