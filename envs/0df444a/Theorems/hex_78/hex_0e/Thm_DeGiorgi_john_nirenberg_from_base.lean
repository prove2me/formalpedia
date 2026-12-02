-- Prove2me | Theorems.hex_78.hex_0e.Thm_DeGiorgi_john_nirenberg_from_base
-- name    : DeGiorgi.john_nirenberg_from_base
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T16:16:12.94716+00:00
-- url     : https://prove2.me/theorems/780e5f0a-95cc-5179-b448-0331151b1c56
-- title:
--   De Giorgi: john nirenberg from base
-- statement:
--   **John-Nirenberg iteration from a base level.**
--
--   This is a variant of `john_nirenberg` (and `john_nirenberg_iteration`) where the
--   one-step decay hypothesis `h_decay` is only assumed for `lam ≥ A` (instead of for
--   all `lam > 0`). The exponential decay conclusion holds for all `t > 0`, with a
--   slightly larger constant prefactor `1/θ²` to absorb the base case `t ≤ A`.
--
--   **Proof sketch (pure math)**:
--   - For `t > A`: decompose `t = A + k·A + r` with `0 < r ≤ A`. Iterate h_decay
--     `k` times from level `A + r` to get `vol(E_t) ≤ θ^k · vol(E_{A+r}) ≤ θ^k · vol(B)`.
--     The exponential bound follows from `θ^k ≤ (1/θ²) · exp(-t · (-log θ / A))`.
--   - For `t ≤ A`: `vol(E_t) ≤ vol(B)` trivially, and the RHS is at least
--     `(1/θ²) · vol(B) · exp(-A · (-log θ / A)) = (1/θ²) · vol(B) · θ ≥ vol(B)/θ ≥ vol(B)`.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Oscillation/LocalJohnNirenberg.lean#L815-L947
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Oscillation/LocalJohnNirenberg.lean#L815-L947

import Definitions.hex_08.hex_57.Def_DeGiorgi_Oscillation_BMO
import Definitions.hex_29.hex_8d.Def_DeGiorgi_Oscillation_LocalJohnNirenberg
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem DeGiorgi.john_nirenberg_from_base
    {u : E → ℝ} {x₀ : E} {r : ℝ} {A θ : ℝ}
    (_hr : 0 < r) (hu_meas : Measurable u)
    (hA : 0 < A) (hθ_pos : 0 < θ) (hθ_lt : θ < 1)
    (h_decay : ∀ lam : ℝ, A ≤ lam →
      volume ({x ∈ Metric.ball x₀ r |
        ‖u x - ⨍ y in Metric.ball x₀ r, u y ∂volume‖ > lam + A}) ≤
        ENNReal.ofReal θ *
          volume ({x ∈ Metric.ball x₀ r |
            ‖u x - ⨍ y in Metric.ball x₀ r, u y ∂volume‖ > lam}))
    (t : ℝ) (_ht : 0 < t) :
    volume ({x ∈ Metric.ball x₀ r |
      ‖u x - ⨍ y in Metric.ball x₀ r, u y ∂volume‖ > t}) ≤
    ENNReal.ofReal (1 / θ ^ 2) * volume (Metric.ball x₀ r) *
      ENNReal.ofReal (Real.exp (-t * (-Real.log θ / A))) := by sorry
