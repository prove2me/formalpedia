-- Prove2me | Theorems.hex_a9.hex_df.Thm_DeGiorgi_super_norm_fderivVec_eq_norm_fderiv
-- name    : DeGiorgi.super_norm_fderivVec_eq_norm_fderiv
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:06:16.846525+00:00
-- url     : https://prove2.me/theorems/a9df3a62-c2e7-5e8b-bae7-651b4445f30b
-- title:
--   De Giorgi: super norm fderiv Vec eq norm fderiv
-- statement:
--   The De Giorgi construction uses the super norm fderiv Vec eq norm fderiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/TestFunctions.lean#L120-L124
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/TestFunctions.lean#L120-L124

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
omit [NeZero d]

theorem DeGiorgi.super_norm_fderivVec_eq_norm_fderiv
    {η : E → ℝ} {x : E} :
    ‖superFderivVec η x‖ = ‖fderiv ℝ η x‖ := by sorry
