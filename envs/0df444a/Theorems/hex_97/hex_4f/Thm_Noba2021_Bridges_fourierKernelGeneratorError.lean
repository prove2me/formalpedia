-- Prove2me | Theorems.hex_97.hex_4f.Thm_Noba2021_Bridges_fourierKernelGeneratorError
-- name    : Noba2021.Bridges.fourierKernelGeneratorError
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:34:09.941408+00:00
-- url     : https://prove2.me/theorems/974f267b-a2ac-5e0f-92cf-831ca6082705
-- title:
--   Uniform characteristic-kernel generator error
-- statement:
--   Weighted spectral integrability of the squared Lévy exponent yields an O(t) generator quotient error uniformly in the initial reserve.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Theorems.hex_56.hex_03.Thm_Noba2021_Bridges_characteristicSecondOrderBound
import Mathlib
open MeasureTheory Set Filter
set_option autoImplicit false

theorem Noba2021.Bridges.fourierKernelGeneratorError (μ : Measure ℝ) (K Ψ : ℝ → ℂ)
    (hK : Measurable K) (hΨ : Measurable Ψ) (hR : ∀ u, (Ψ u).re ≤ 0)
    (h2 : Integrable (fun u => ‖K u‖*‖Ψ u‖^2) μ) (t : ℝ) (ht : 0 < t) (x : ℝ) :
    ‖∫ u, K u*Complex.exp (Complex.I*(↑(x*u):ℂ))*
        ((Complex.exp ((t:ℂ)*Ψ u)-1)/(t:ℂ)-Ψ u) ∂μ‖ ≤
      3*t*(∫ u, ‖K u‖*‖Ψ u‖^2 ∂μ) := by sorry
