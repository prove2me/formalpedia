-- Prove2me | Theorems.hex_d9.hex_ee.Thm_DeGiorgi_one_add_power_half_memLp_on_ball
-- name    : DeGiorgi.one_add_power_half_memLp_on_ball
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:12:51.416859+00:00
-- url     : https://prove2.me/theorems/d9eec9e7-b6fb-55ba-a8b6-98e825c63d60
-- title:
--   De Giorgi: one add power half mem Lp on ball
-- statement:
--   The De Giorgi construction uses the one add power half mem Lp on ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/RegularizationSupport.lean#L330-L347
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/RegularizationSupport.lean#L330-L347

import Definitions.hex_d3.hex_b9.Def_DeGiorgi_Supersolutions_TestFunctions
import Definitions.hex_c6.hex_d9.Def_DeGiorgi_Supersolutions_RegularizationSupport
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))
set_option maxHeartbeats 200000
omit [NeZero d]

theorem DeGiorgi.one_add_power_half_memLp_on_ball
    {u : E → ℝ} {p s : ℝ}
    (hp : 0 ≤ p) (_hs : 0 < s)
    (hu : MemW1pWitness 2 u (Metric.ball (0 : E) s))
    (hpInt : IntegrableOn (fun x => |u x| ^ p) (Metric.ball (0 : E) s) volume) :
    MemLp (fun x => 1 + |u x| ^ (p / 2)) 2 (volume.restrict (Metric.ball (0 : E) s)) := by sorry
