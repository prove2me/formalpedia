-- Prove2me | Theorems.hex_5f.hex_70.Thm_DeGiorgi_supersolution_integrableOn_ball_one_rpow
-- name    : DeGiorgi.supersolution_integrableOn_ball_one_rpow
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:17:01.65104+00:00
-- url     : https://prove2.me/theorems/5f709631-e162-5b94-a171-7e2cffa11635
-- title:
--   De Giorgi: supersolution integrable On ball one rpow
-- statement:
--   The De Giorgi construction uses the supersolution integrable On ball one rpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/ForwardIteration/Basics.lean#L92-L114
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/ForwardIteration/Basics.lean#L92-L114

import Definitions.hex_c6.hex_d9.Def_DeGiorgi_Supersolutions_RegularizationSupport
import Definitions.hex_a6.hex_d1.Def_DeGiorgi_Supersolutions_ForwardIteration_Basics
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))

theorem DeGiorgi.supersolution_integrableOn_ball_one_rpow
    (A : NormalizedEllipticCoeff d (Metric.ball (0 : E) 1))
    {u : E → ℝ} {p : ℝ}
    (hp : 0 < p) (hp2 : p ≤ 2)
    (hsuper : IsSupersolution A.1 u) :
    IntegrableOn (fun x => |u x| ^ p) (Metric.ball (0 : E) 1) volume := by sorry
