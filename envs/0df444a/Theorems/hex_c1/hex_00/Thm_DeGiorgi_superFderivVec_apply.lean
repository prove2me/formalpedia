-- Prove2me | Theorems.hex_c1.hex_00.Thm_DeGiorgi_superFderivVec_apply
-- name    : DeGiorgi.superFderivVec_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:06:16.995748+00:00
-- url     : https://prove2.me/theorems/c100a782-4a48-5f23-9e2c-1f21706a5459
-- title:
--   De Giorgi: super Fderiv Vec apply
-- statement:
--   The De Giorgi construction uses the super Fderiv Vec apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/TestFunctions.lean#L107-L117
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/TestFunctions.lean#L107-L117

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

theorem DeGiorgi.superFderivVec_apply
    {η : E → ℝ} {x : E} (i : Fin d) :
    superFderivVec η x i = (fderiv ℝ η x) (EuclideanSpace.single i 1) := by sorry
