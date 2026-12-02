-- Prove2me | Theorems.hex_ad.hex_e8.Thm_DeGiorgi_sobolev_prepare_on_ball
-- name    : DeGiorgi.sobolev_prepare_on_ball
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:36:31.273168+00:00
-- url     : https://prove2.me/theorems/ade82258-ea0e-54e8-b42d-7552b70477d8
-- title:
--   De Giorgi: sobolev prepare on ball
-- statement:
--   Generic local Sobolev preparation on a ball: zero-extend a `W₀^{1,2}` ball
--   witness to the whole space, apply Sobolev, then restrict back. This is the
--   Chapter 06 analogue of the private Chapter 05 helper for cutoff functions.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Basics.lean#L184-L286
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Basics.lean#L184-L286

import Definitions.hex_bd.hex_92.Def_DeGiorgi_MoserIteration_Sequences
import Mathlib.Topology.MetricSpace.Thickening
import Definitions.hex_0d.hex_f1.Def_DeGiorgi_MoserIteration_CutoffPrep_Basics
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.sobolev_prepare_on_ball
    {x₀ : E} {s : ℝ} {v : E → ℝ}
    (hd : 2 < (d : ℝ))
    (_hs : 0 < s)
    (hvW01 : MemW01p 2 v (Metric.ball x₀ s))
    (hv_support : tsupport v ⊆ Metric.ball x₀ s) :
    ∃ hwv_real :
      MemW1pWitness (ENNReal.ofReal (2 : ℝ)) v (Metric.ball x₀ s),
      eLpNorm v
          (ENNReal.ofReal ((d : ℝ) * 2 / ((d : ℝ) - 2)))
          (volume.restrict (Metric.ball x₀ s)) ≤
        ENNReal.ofReal (C_gns d 2) *
          eLpNorm (fun x => ‖hwv_real.weakGrad x‖) 2
            (volume.restrict (Metric.ball x₀ s)) := by sorry
