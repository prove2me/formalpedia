-- Prove2me | Theorems.hex_8f.hex_73.Thm_MathlibGap_Gamma_ratio_high_height
-- name    : MathlibGap.Gamma_ratio_high_height
-- status  : Proved
-- author  : @domodus
-- created : 2026-11-27T18:35:29.858581+00:00
-- url     : https://prove2.me/theorems/8f734f73-ea99-5e1e-b705-5854f622c395
-- title:
--   Ratio of Gamma values at height $T$: $\Gamma(w_1+iT)/\Gamma(w_2+iT)\approx(iT)^{w_1-w_2}$ with explicit error
-- statement:
--   Let $T\ge4$ and let $w_1,w_2$ be complex numbers with $\operatorname{Re}w_j>0$ and $|w_j|\le\frac34T$. Put
--   $$\varepsilon=\frac{6(1+|w_1|)^2}{T}+\frac{6(1+|w_2|)^2}{T}.$$
--   Then
--   $$\Big|\frac{\Gamma(w_1+iT)}{\Gamma(w_2+iT)}\,e^{(w_2-w_1)(\log T+i\pi/2)}-1\Big|\le\varepsilon\,e^{\varepsilon}.$$
--   Since $e^{\log T+i\pi/2}=iT$, this says $\Gamma(w_1+iT)/\Gamma(w_2+iT)=(iT)^{w_1-w_2}\,(1+O(\varepsilon))$ with an explicit constant, uniformly in $w_1,w_2$ up to size $T$. The proof expands $\log\Gamma(w+iT)$ by Stirling's formula around $iT$.
-- source:
--   Stirling's formula for log Gamma, used through the platform theorem TaoFivePrimes.rh_high_height_complex_stirling (552fceda). Formalized for Prove2Me, Lindelöf hypothesis mission, milestone 17 (fourth moment of zeta).

import Mathlib

namespace MathlibGap

theorem Gamma_ratio_high_height {T : ℝ} (hT : 4 ≤ T) {w₁ w₂ : ℂ} (h1 : 0 < w₁.re)
    (h2 : 0 < w₂.re) (hw1 : ‖w₁‖ ≤ 3 * T / 4) (hw2 : ‖w₂‖ ≤ 3 * T / 4) :
    ‖Complex.Gamma (w₁ + T * Complex.I) / Complex.Gamma (w₂ + T * Complex.I) *
        Complex.exp ((w₂ - w₁) * (Real.log T + Real.pi / 2 * Complex.I)) - 1‖ ≤
      (6 * (1 + ‖w₁‖) ^ 2 / T + 6 * (1 + ‖w₂‖) ^ 2 / T) *
        Real.exp (6 * (1 + ‖w₁‖) ^ 2 / T + 6 * (1 + ‖w₂‖) ^ 2 / T) := by sorry

end MathlibGap
