-- Prove2me | Theorems.hex_d0.hex_91.Thm_AvramDividend_Classical_causal_renewal_truncated_primitive_deriv
-- name    : AvramDividend.Classical.causal_renewal_truncated_primitive_deriv
-- status  : Proved
-- author  : @WillR
-- created : 2026-10-25T09:54:10.158563+00:00
-- url     : https://prove2.me/theorems/d091ff4f-8bf5-4d98-8b51-5b4542df3d81
-- title:
--   Fundamental theorem of calculus for a truncated renewal-density primitive
-- statement:
--   Under the established causal convolution-power bounds and positive-time continuity, the renewal-density primitive with any strictly positive lower integration endpoint differentiates to its density at every greater endpoint. This verifies the positive-time differentiability branch of the Esscher renewal scale representation while isolating integrability at the origin.

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Theorems.hex_57.hex_78.Thm_AvramDividend_Classical_causal_renewal_density_continuous_of_convolution_bounds
import Theorems.hex_d1.hex_c7.Thm_AvramDividend_Classical_causal_renewal_density_interval_integrable_away_zero

open AvramDividend.Classical MeasureTheory Set intervalIntegral

theorem AvramDividend.Classical.causal_renewal_truncated_primitive_deriv
    (κ : ℝ → ℝ) (F : ℕ → ℝ → ℝ) (ρ : ℝ)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1)
    (hκint : Integrable κ volume)
    (hκcont : ContinuousOn κ (Ioi (0 : ℝ)))
    (hκzero : ∀ x : ℝ, x ≤ 0 → κ x = 0)
    (hκbound : ∀ ε : ℝ, 0 < ε →
      ∃ M : ℝ, ∀ x : ℝ, ε ≤ x → |κ x| ≤ M)
    (hF0 : F 0 = κ)
    (hFsucc : ∀ n : ℕ, F (n + 1) =
      fun x : ℝ => ∫ y : ℝ, κ y * F n (x - y) ∂volume)
    (hFnonneg : ∀ n : ℕ, ∀ x : ℝ, 0 ≤ x → 0 ≤ F n x)
    (hFpoint : ∀ n : ℕ, ∀ x : ℝ, 0 < x →
      F n x ≤ ((n + 1 : ℝ) ^ 2 * ρ ^ (n + 1)) / x)
    (a x : ℝ) (ha : 0 < a) (hax : a ≤ x) :
    deriv (fun b : ℝ =>
      ∫ y in a..b, (∑' n : ℕ,
        if n = 0 then (0 : ℝ) else F (n - 1) y)) x =
      ∑' n : ℕ, if n = 0 then (0 : ℝ) else F (n - 1) x := by sorry
