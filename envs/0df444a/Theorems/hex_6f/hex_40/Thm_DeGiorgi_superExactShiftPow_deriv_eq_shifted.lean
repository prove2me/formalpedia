-- Prove2me | Theorems.hex_6f.hex_40.Thm_DeGiorgi_superExactShiftPow_deriv_eq_shifted
-- name    : DeGiorgi.superExactShiftPow_deriv_eq_shifted
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:09:03.485313+00:00
-- url     : https://prove2.me/theorems/6f40e476-e2ec-5fc9-a9bd-89aafb091c94
-- title:
--   De Giorgi: super Exact Shift Pow deriv eq shifted
-- statement:
--   The De Giorgi construction uses the super Exact Shift Pow deriv eq shifted property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/TestFunctions.lean#L1080-L1094
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/TestFunctions.lean#L1080-L1094

import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Definitions.hex_f1.hex_b5.Def_DeGiorgi_MoserIteration
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
import Definitions.hex_d3.hex_b9.Def_DeGiorgi_Supersolutions_TestFunctions
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μhalf" => (volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ)))

theorem DeGiorgi.superExactShiftPow_deriv_eq_shifted
    {ε a t : ℝ} (hε : 0 < ε) (ht : 0 < t) :
    deriv (superExactShiftPow ε a) t = a * (ε + t) ^ (a - 1) := by sorry
