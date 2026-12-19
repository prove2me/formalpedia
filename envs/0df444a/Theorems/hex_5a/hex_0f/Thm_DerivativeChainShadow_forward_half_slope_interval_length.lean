-- Prove2me | Theorems.hex_5a.hex_0f.Thm_DerivativeChainShadow_forward_half_slope_interval_length
-- name    : DerivativeChainShadow.forward_half_slope_interval_length
-- status  : Proved
-- author  : @labuka
-- created : 2026-11-11T13:41:55.367133+00:00
-- url     : https://prove2.me/theorems/5a0fd74c-4d64-4932-9d4f-d806c8456b1d
-- title:
--   Finite forward-vector length bound from a half-slope interval
-- statement:
--   For any natural number n, complex vectors v_i, and real a≤b with b−a<2, suppose Re(v_i)≥0 for all i. For each nonzero v_i, suppose a≤Im(v_i)/(|v_i|+Re(v_i))≤b. Then Σ_i |v_i| ≤ [(1+(b−a)²/4)/(1−(b−a)²/4)] |Σ_i v_i|. Zero vectors carry no interval restriction; the empty family is included. This concerns supplied finite vectors and does not construct a derivative chain.
-- source:
--   Analytic source commit 7f3954afc3c97eab097220e592a81aef57b5ea80, research-results/new-structures/low-curvature-shadow-20261024/RESULT.md. Checked Lean source frozen in submission_sync/new_formal/low_curvature_geometry/paused_20261027; original compiler syntax byte ranges and full type/axiom records retained. Originality is not asserted.

import Mathlib
set_option autoImplicit false
set_option maxHeartbeats 1200000
open scoped BigOperators
namespace DerivativeChainShadow
end DerivativeChainShadow

theorem DerivativeChainShadow.forward_half_slope_interval_length {n : ℕ} (v : Fin n → ℂ) (a b : ℝ)
    (hf : ∀ i, 0 ≤ (v i).re)
    (ha : ∀ i, v i ≠ 0 → a ≤ (v i).im / (‖v i‖ + (v i).re))
    (hb : ∀ i, v i ≠ 0 → (v i).im / (‖v i‖ + (v i).re) ≤ b)
    (hab : a ≤ b) (hw : b - a < 2) :
    (∑ i, ‖v i‖) ≤ ((1 + (b - a)^2 / 4) / (1 - (b - a)^2 / 4)) * ‖∑ i, v i‖ := by sorry
