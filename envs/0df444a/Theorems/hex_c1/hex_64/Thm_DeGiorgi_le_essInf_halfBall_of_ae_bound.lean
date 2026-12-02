-- Prove2me | Theorems.hex_c1.hex_64.Thm_DeGiorgi_le_essInf_halfBall_of_ae_bound
-- name    : DeGiorgi.le_essInf_halfBall_of_ae_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:49:00.704159+00:00
-- url     : https://prove2.me/theorems/c1648723-559d-56f2-ba16-1696907fd59a
-- title:
--   De Giorgi: le ess Inf half Ball of ae bound
-- statement:
--   An a.e. lower bound on the half ball upgrades to an essential-infimum
--   bound on the half ball.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Harnack.lean#L71-L98
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Harnack.lean#L71-L98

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

theorem DeGiorgi.le_essInf_halfBall_of_ae_bound
    {u : E → ℝ} {c C : ℝ}
    (hlow : ∀ᵐ x ∂μhalf, c ≤ u x)
    (hupp : ∀ᵐ x ∂μhalf, u x ≤ C) :
    c ≤ essInf u μhalf := by sorry
