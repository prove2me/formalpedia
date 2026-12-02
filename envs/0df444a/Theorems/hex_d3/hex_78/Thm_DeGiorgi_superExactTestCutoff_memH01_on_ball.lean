-- Prove2me | Theorems.hex_d3.hex_78.Thm_DeGiorgi_superExactTestCutoff_memH01_on_ball
-- name    : DeGiorgi.superExactTestCutoff_memH01_on_ball
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:08:45.656158+00:00
-- url     : https://prove2.me/theorems/d378bc5a-e503-504b-b282-558968cf4d8f
-- title:
--   De Giorgi: super Exact Test Cutoff mem H01 on ball
-- statement:
--   The De Giorgi construction uses the super Exact Test Cutoff mem H01 on ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/TestFunctions.lean#L915-L946
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/TestFunctions.lean#L915-L946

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

theorem DeGiorgi.superExactTestCutoff_memH01_on_ball
    {u η : E → ℝ} {ε a s Cη : ℝ}
    (_hs : 0 < s) (hs1 : s ≤ 1)
    (hε : 0 < ε) (ha : a < 1)
    (hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1))
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (hη_sub_ball : tsupport η ⊆ Metric.ball (0 : E) s) :
    MemH01 (superExactTestCutoff η u ε a) (Metric.ball (0 : E) s) := by sorry
