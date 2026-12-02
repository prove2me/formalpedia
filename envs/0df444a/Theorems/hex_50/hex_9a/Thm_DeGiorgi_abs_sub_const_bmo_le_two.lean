-- Prove2me | Theorems.hex_50.hex_9a.Thm_DeGiorgi_abs_sub_const_bmo_le_two
-- name    : DeGiorgi.abs_sub_const_bmo_le_two
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T16:15:38.548255+00:00
-- url     : https://prove2.me/theorems/509a9e67-71dc-5343-b268-72d691a884b7
-- title:
--   De Giorgi: abs sub const bmo le two
-- statement:
--   The absolute value function `|u - c|` has BMO seminorm at most `2M`
--   whenever `u` has BMO seminorm at most `M`. Uses the reverse triangle inequality
--   `||a| - |b|| ≤ |a - b|`.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Oscillation/LocalJohnNirenberg.lean#L162-L278
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Oscillation/LocalJohnNirenberg.lean#L162-L278

import Definitions.hex_08.hex_57.Def_DeGiorgi_Oscillation_BMO
import Definitions.hex_29.hex_8d.Def_DeGiorgi_Oscillation_LocalJohnNirenberg
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem DeGiorgi.abs_sub_const_bmo_le_two
    {M : ℝ} {u : E → ℝ} {c : ℝ} {z : E} {s : ℝ} (hs : 0 < s)
    (hu_int : IntegrableOn u (Metric.ball z s) volume)
    (hu_bmo : (⨍ x in Metric.ball z s,
      ‖u x - ⨍ y in Metric.ball z s, u y ∂volume‖ ∂volume) ≤ M) :
    (⨍ x in Metric.ball z s,
      ‖ |u x - c| - ⨍ y in Metric.ball z s, |u y - c| ∂volume‖ ∂volume) ≤ 2 * M := by sorry
