-- Prove2me | Theorems.hex_c0.hex_47.Thm_LeblSCV_Shared_circleIntegral_mul_deriv_div_factored
-- name    : LeblSCV.Shared.circleIntegral_mul_deriv_div_factored
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T10:06:42.254852+00:00
-- url     : https://prove2.me/theorems/c047924e-9a96-4b39-8fb7-1a0d00551d83
-- title:
--   Weighted argument principle: $\frac{1}{2\pi i}\oint \varphi\, h'/h = \sum \varphi(\alpha_i)$
-- statement:
--   Let $0<\rho<R$. Let $g$ and $\varphi$ be holomorphic on $\{|w|<R\}$, with $g$ having no zeros on the closed disc $\{|w|\le\rho\}$, and let $\alpha_1,\dots,\alpha_m$ be points with $|\alpha_i|<\rho$ (repetitions allowed). Put
--   $$h(w)=\Big(\prod_{i=1}^{m}(w-\alpha_i)\Big)\,g(w).$$
--   Then
--   $$\oint_{|\zeta|=\rho}\varphi(\zeta)\,\frac{h'(\zeta)}{h(\zeta)}\,d\zeta \;=\; 2\pi i\sum_{i=1}^{m}\varphi(\alpha_i).$$
--
--   This is the one-variable argument principle with a holomorphic weight, for a function whose zeros inside the circle have been factored out. With $\varphi\equiv 1$ it counts the zeros with multiplicity; with $\varphi(\zeta)=\zeta^j$ it gives their $j$-th power sum, which is how the coefficients of the Weierstrass polynomial are shown to be holomorphic.
--
--   **Formalization Note.** The circle integral is Mathlib's `circleIntegral` over the positively oriented circle of radius $\rho$ about $0$; $h'$ is `deriv` of the displayed product, and the right side is `2 * π * I * (s.map φ).sum` for the multiset $s$ of the $\alpha_i$.
-- source:
--   J. Lebl, Tasty Bits of Several Complex Variables, version 4.4 (2026), https://www.jirka.org/scv/scv.pdf, Appendix B, Theorem B.25 (argument principle), as used in the proof of Theorem 6.2.3 (Weierstrass preparation theorem), pp. 170-171 (counting zeros and computing their power sums by contour integrals).

import Mathlib

namespace LeblSCV.Shared

theorem circleIntegral_mul_deriv_div_factored {R ρ : ℝ} (hρ : 0 < ρ) (hρR : ρ < R)
    {g φ : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball 0 R))
    (hgK : ∀ w ∈ Metric.closedBall (0 : ℂ) ρ, g w ≠ 0)
    (hφ : DifferentiableOn ℂ φ (Metric.ball 0 R)) (s : Multiset ℂ)
    (hs : ∀ α ∈ s, α ∈ Metric.ball (0 : ℂ) ρ) :
    (∮ ζ in C(0, ρ), φ ζ * deriv (fun w => (s.map (fun α => w - α)).prod * g w) ζ /
      ((s.map (fun α => ζ - α)).prod * g ζ)) = 2 * Real.pi * Complex.I * (s.map φ).sum := by sorry

end LeblSCV.Shared
