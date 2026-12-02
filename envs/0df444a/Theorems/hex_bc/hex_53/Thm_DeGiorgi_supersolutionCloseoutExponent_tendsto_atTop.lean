-- Prove2me | Theorems.hex_bc.hex_53.Thm_DeGiorgi_supersolutionCloseoutExponent_tendsto_atTop
-- name    : DeGiorgi.supersolutionCloseoutExponent_tendsto_atTop
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:19:46.823597+00:00
-- url     : https://prove2.me/theorems/bc53be8a-5aeb-5b8f-beb4-fd624842e0ff
-- title:
--   De Giorgi: supersolution Closeout Exponent tendsto at Top
-- statement:
--   The De Giorgi construction uses the supersolution Closeout Exponent tendsto at Top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/InverseIteration.lean#L419-L423
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/InverseIteration.lean#L419-L423

import Definitions.hex_a5.hex_2b.Def_DeGiorgi_Supersolutions_InverseOneStep
import Definitions.hex_3b.hex_8f.Def_DeGiorgi_Supersolutions_InverseIteration
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))

theorem DeGiorgi.supersolutionCloseoutExponent_tendsto_atTop
    (hd : 2 < (d : ℝ)) :
    Filter.Tendsto (fun n : ℕ => 2 * moserChi d ^ n) Filter.atTop Filter.atTop := by sorry
