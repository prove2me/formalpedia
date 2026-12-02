-- Prove2me | Theorems.hex_c8.hex_70.Thm_DeGiorgi_john_nirenberg_local
-- name    : DeGiorgi.john_nirenberg_local
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T16:16:20.852992+00:00
-- url     : https://prove2.me/theorems/c8704339-496b-559d-82b1-3b1f24e2c6af
-- title:
--   De Giorgi: john nirenberg local
-- statement:
--   The full local John-Nirenberg inequality: if `u` has BMO seminorm at most `M`
--   on all sub-balls of `ball(x₀, 6R)`, then the level sets of `|u - (u)_B|` on `B = ball(x₀, R)`
--   decay exponentially.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Oscillation/LocalJohnNirenberg.lean#L1569-L2065
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Oscillation/LocalJohnNirenberg.lean#L1569-L2065

import Definitions.hex_08.hex_57.Def_DeGiorgi_Oscillation_BMO
import Definitions.hex_29.hex_8d.Def_DeGiorgi_Oscillation_LocalJohnNirenberg
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)
set_option maxHeartbeats 1000000

theorem DeGiorgi.john_nirenberg_local
    {u : E → ℝ} {x₀ : E} {R M : ℝ}
    (hR : 0 < R) (hM : 0 < M)
    (_hu_meas : Measurable u)
    (hu_int : IntegrableOn u (Metric.ball x₀ (6 * R)) volume)
    (hu_bmo : ∀ (z : E) (s : ℝ), 0 < s →
      Metric.closedBall z s ⊆ Metric.ball x₀ (6 * R) →
      (⨍ x in Metric.ball z s, ‖u x - ⨍ y in Metric.ball z s, u y ∂volume‖ ∂volume) ≤ M)
    {t : ℝ} (ht : 0 < t) :
    volume ({x ∈ Metric.ball x₀ R |
      ‖u x - ⨍ y in Metric.ball x₀ R, u y ∂volume‖ > t}) ≤
    ENNReal.ofReal (C_JN d) * volume (Metric.ball x₀ R) *
      ENNReal.ofReal (Real.exp (-t / (C_JN d * M))) := by sorry
