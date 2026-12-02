-- Prove2me | Theorems.hex_8f.hex_65.Thm_DeGiorgi_JNBall_fivefold_subset_sixBall
-- name    : DeGiorgi.JNBall.fivefold_subset_sixBall
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T16:15:12.500762+00:00
-- url     : https://prove2.me/theorems/8f65431c-61a9-56d0-a049-feb79be8b19e
-- title:
--   JNBall: fivefold subset six Ball
-- statement:
--   The five-fold enlargement of a JNBall stays inside the five-fold enlargement
--   of the ambient ball.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Oscillation/LocalJohnNirenberg.lean#L127-L136
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Oscillation/LocalJohnNirenberg.lean#L127-L136

import Definitions.hex_08.hex_57.Def_DeGiorgi_Oscillation_BMO
import Definitions.hex_29.hex_8d.Def_DeGiorgi_Oscillation_LocalJohnNirenberg
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem DeGiorgi.JNBall.fivefold_subset_sixBall {x₀ : E} {R : ℝ} (b : JNBall x₀ R) :
    Metric.ball b.center (5 * b.radius) ⊆ Metric.ball x₀ (6 * R) := by sorry
