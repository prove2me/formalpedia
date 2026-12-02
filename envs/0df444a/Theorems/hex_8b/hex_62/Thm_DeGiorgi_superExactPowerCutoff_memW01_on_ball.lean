-- Prove2me | Theorems.hex_8b.hex_62.Thm_DeGiorgi_superExactPowerCutoff_memW01_on_ball
-- name    : DeGiorgi.superExactPowerCutoff_memW01_on_ball
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:08:42.812044+00:00
-- url     : https://prove2.me/theorems/8b62306b-dfe7-553a-87c4-c8bdce318638
-- title:
--   De Giorgi: super Exact Power Cutoff mem W01 on ball
-- statement:
--   The De Giorgi construction uses the super Exact Power Cutoff mem W01 on ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/TestFunctions.lean#L882-L913
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Supersolutions/TestFunctions.lean#L882-L913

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

theorem DeGiorgi.superExactPowerCutoff_memW01_on_ball
    {u η : E → ℝ} {ε a s Cη : ℝ}
    (_hs : 0 < s) (hs1 : s ≤ 1)
    (hε : 0 < ε) (ha : a < 1)
    (hu1 : MemW1pWitness 2 u (Metric.ball (0 : E) 1))
    (hη : ContDiff ℝ (⊤ : ℕ∞) η)
    (hη_bound : ∀ x, |η x| ≤ 1)
    (hη_grad_bound : ∀ x, ‖fderiv ℝ η x‖ ≤ Cη)
    (hη_sub_ball : tsupport η ⊆ Metric.ball (0 : E) s) :
    MemW01p 2 (superExactPowerCutoff η u ε a) (Metric.ball (0 : E) s) := by sorry
