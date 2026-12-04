-- Prove2me | Theorems.hex_4f.hex_83.Thm_FiniteEnergyPlane_lintegral_ball_deriv_admissible_le
-- name    : FiniteEnergyPlane.lintegral_ball_deriv_admissible_le
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-04T22:21:54.863118+00:00
-- url     : https://prove2.me/theorems/4f831e7b-6f8f-5b67-a7b6-d529e204de24
-- title:
--   Uniform bound on the radial term of Hofer's energy over admissible functions
-- statement:
--   Let $K\ge 0$ and let $\varphi:\mathbb{R}\to[0,1]$ be smooth and nondecreasing (an admissible function in Hofer's energy). Then
--   $$\int_{\{|z|<1\}}\varphi'\!\Big(\tfrac{K(|z|^2-1)}{2}\Big)\,K^2|z|^2\,ds\,dt\;\le\;2\pi K .$$
--   The bound is uniform in $\varphi$.
--
--   This controls the part of Hofer's energy of a radial lift $z\mapsto e^{K(|z|^2-1)}w(z)$ that comes from the $\mathbb{R}$-coordinate, uniformly over the supremum defining the energy.
--
--   **Formalization Note** $\varphi$ satisfies `Admissible φ` from `FiniteEnergyPlane_Setting`; the integral is the lower Lebesgue integral over `ball (0 : ℂ) 1` of `ENNReal.ofReal` of the integrand, and the bound is `ENNReal.ofReal (2 * π * K)`.
-- source:
--   H. Hofer, Pseudoholomorphic curves in symplectizations with applications to the Weinstein conjecture in dimension three, Invent. Math. 114 (1993), 515–563, § 3; U. Hryniewicz, Systems of global surfaces of section for dynamically convex Reeb flows on the 3-sphere, J. Symplectic Geom. 12 (2014), 791–862, arXiv:1105.2077, § 3.2

import Definitions.hex_8d.hex_39.Def_FiniteEnergyPlane_Setting

namespace FiniteEnergyPlane

open Metric MeasureTheory

/-- A uniform bound over admissible functions: for `K ≥ 0` and every admissible `φ`,
`∫_{|z|<1} φ'(K(|z|² - 1)/2) K² |z|² ≤ 2πK`. -/
theorem lintegral_ball_deriv_admissible_le (φ : ℝ → ℝ) (hφ : Admissible φ) (K : ℝ)
    (hK : 0 ≤ K) :
    ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (deriv φ (K * (‖z‖ ^ 2 - 1) / 2) * (K ^ 2 * ‖z‖ ^ 2)) ≤
      ENNReal.ofReal (2 * Real.pi * K) := by
  sorry

end FiniteEnergyPlane
