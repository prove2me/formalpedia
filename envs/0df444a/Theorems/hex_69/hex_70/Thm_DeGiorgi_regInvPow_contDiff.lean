-- Prove2me | Theorems.hex_69.hex_70.Thm_DeGiorgi_regInvPow_contDiff
-- name    : DeGiorgi.regInvPow_contDiff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:08:27.144027+00:00
-- url     : https://prove2.me/theorems/6970fc2c-d3dc-5049-b062-8ad9468b8969
-- title:
--   De Giorgi: reg Inv Pow cont Diff
-- statement:
--   The De Giorgi construction uses the reg Inv Pow cont Diff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/TestFunctions.lean#L361-L370
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/TestFunctions.lean#L361-L370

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

theorem DeGiorgi.regInvPow_contDiff {ε p : ℝ} (hε : 0 < ε) :
    ContDiff ℝ (⊤ : ℕ∞) (regInvPow ε p) := by sorry
