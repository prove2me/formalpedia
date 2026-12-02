-- Prove2me | Theorems.hex_92.hex_b1.Thm_DeGiorgi_essSup_halfBall_le_of_ae_bound
-- name    : DeGiorgi.essSup_halfBall_le_of_ae_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:48:59.175747+00:00
-- url     : https://prove2.me/theorems/92b1666e-4201-545a-aff8-4e94c5184984
-- title:
--   De Giorgi: ess Sup half Ball le of ae bound
-- statement:
--   An a.e. upper bound on the half ball upgrades to an essential-supremum
--   bound on the half ball.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Harnack.lean#L40-L65
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Harnack.lean#L40-L65

import Definitions.hex_2c.hex_e4.Def_DeGiorgi_DeGiorgiIteration
import Definitions.hex_19.hex_f3.Def_DeGiorgi_Localization
import Definitions.hex_38.hex_9b.Def_DeGiorgi_WeakHarnack
import Definitions.hex_22.hex_ce.Def_DeGiorgi_FiniteCover
import Definitions.hex_2f.hex_45.Def_DeGiorgi_ScaledBallEstimates
import Definitions.hex_b6.hex_79.Def_DeGiorgi_Support_MeasureBounds
import Definitions.hex_0f.hex_d3.Def_DeGiorgi_Support_IterationConstants
import Mathlib.MeasureTheory.Function.EssSup
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Compactness.Compact
import Definitions.hex_03.hex_b3.Def_DeGiorgi_Harnack
set_option autoImplicit false
noncomputable section
open MeasureTheory
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
local notation "μ1" => volume.restrict (Metric.ball (0 : E) 1)
local notation "μhalf" => volume.restrict (Metric.ball (0 : E) (1 / 2 : ℝ))
set_option maxHeartbeats 5000000
set_option maxHeartbeats 5000000
omit [NeZero d]

theorem DeGiorgi.essSup_halfBall_le_of_ae_bound
    {u : E → ℝ} {C : ℝ}
    (h_nonneg : ∀ᵐ x ∂μhalf, 0 ≤ u x)
    (hbound : ∀ᵐ x ∂μhalf, u x ≤ C) :
    essSup u μhalf ≤ C := by sorry
