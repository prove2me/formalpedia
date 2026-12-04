-- Prove2me | Theorems.hex_92.hex_cc.Thm_FractionalTorusHeatTrace_stableSubordinator_fourier_density_and_ray_rotation
-- name    : FractionalTorusHeatTrace.stableSubordinator_fourier_density_and_ray_rotation
-- status  : Proved
-- author  : @Shiv__0
-- created : 2026-12-03T08:16:41.546962+00:00
-- url     : https://prove2.me/theorems/92cca7b8-c87f-5a7d-b586-00e06a928535
-- title:
--   Fourier inversion density and ray rotation for the $(\alpha/2)$-stable subordinator
-- statement:
--   Let $\alpha \in (0, 2)$ and let $\mu$ be the one-sided $(\alpha/2)$-stable subordinator probability measure on $(0, \infty)$, characterized by $\int_0^\infty e^{-\lambda u}\,d\mu(u) = e^{-\lambda^{\alpha/2}}$ for all $\lambda \ge 0$. Define the Fourier-inversion density $p : \mathbb{R} \to \mathbb{R}$ by
--
--   $$
--   p(u) = \frac{1}{\pi}\operatorname{Re} \int_0^\infty \exp\!\left(-i\eta u - \eta^{\alpha/2} e^{-i\pi\alpha/4}\right) d\eta.
--   $$
--
--   Then:
--
--   1. $p$ is continuous and everywhere nonnegative on $\mathbb{R}$.
--   2. $\mu$ has Radon–Nikodym density $p$ with respect to Lebesgue measure on $\mathbb{R}$, i.e., $d\mu(u) = p(u)\,du$.
--   3. For every $u > 0$ and every rotation angle $\theta \in [0, \pi/2]$ satisfying $(\theta + \pi/2)(\alpha/2) < \pi/2$, the contour integral rotates onto the ray $\eta = r e^{-i\theta}$:
--
--   $$
--   \int_0^\infty \exp\!\left(-i\eta u - \eta^{\alpha/2} e^{-i\pi\alpha/4}\right) d\eta = \int_0^\infty \exp\!\left(-i u r e^{-i\theta} - r^{\alpha/2} e^{-i(\theta + \pi/2)\alpha/2}\right) e^{-i\theta}\,dr.
--   $$
--
--   This density representation and ray-rotation identity power both Pollard's series expansion for $0 < \alpha < 1$ and the Gevrey remainder analysis for $1 < \alpha < 2$.
--
--   **Formalization Note** Fractional powers of positive real variables $\eta^{\alpha/2}$ and $r^{\alpha/2}$ are written via real `rpow` coerced to $\mathbb{C}$, avoiding complex branch-cut ambiguities.
-- source:
--   Pollard 1946, The representation of e^{-x^λ} as a Laplace integral (Bull. AMS 52, 908-910); supporting lemma for Open Problem target (Parts 4 and 5)

import Definitions.hex_af.hex_2d.Def_FractionalTorusHeatTrace_Lattice
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

set_option autoImplicit false

open MeasureTheory

namespace FractionalTorusHeatTrace

theorem stableSubordinator_fourier_density_and_ray_rotation
    (α : ℝ) (hα0 : 0 < α) (hα2 : α < 2)
    (μ : Measure ℝ) (hμ : IsStableSubordinatorMeasure α μ) :
    let p : ℝ → ℝ := fun u =>
      (1 / Real.pi) *
        (∫ η in Set.Ioi (0 : ℝ),
          Complex.exp (-Complex.I * (η : ℂ) * (u : ℂ) -
            ((η ^ (α / 2) : ℝ) : ℂ) *
              Complex.exp (-Complex.I * ((Real.pi * α / 4 : ℝ) : ℂ)))).re
    Continuous p ∧
    (∀ u : ℝ, 0 ≤ p u) ∧
    μ = volume.withDensity (fun u => ENNReal.ofReal (p u)) ∧
    (∀ (u θ : ℝ), 0 < u → 0 ≤ θ → θ ≤ Real.pi / 2 →
      (θ + Real.pi / 2) * (α / 2) < Real.pi / 2 →
      (∫ η in Set.Ioi (0 : ℝ),
        Complex.exp (-Complex.I * (η : ℂ) * (u : ℂ) -
          ((η ^ (α / 2) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((Real.pi * α / 4 : ℝ) : ℂ)))) =
      ∫ r in Set.Ioi (0 : ℝ),
        Complex.exp (-Complex.I * (u : ℂ) * (r : ℂ) * Complex.exp (-Complex.I * (θ : ℂ)) -
          ((r ^ (α / 2) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (((θ + Real.pi / 2) * (α / 2) : ℝ) : ℂ))) *
          Complex.exp (-Complex.I * (θ : ℂ))) := by sorry

end FractionalTorusHeatTrace
