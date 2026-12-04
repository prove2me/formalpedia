-- Prove2me | Theorems.hex_c7.hex_0c.Thm_FractionalTorusHeatTrace_stableSubordinator_density_gevrey_truncation
-- name    : FractionalTorusHeatTrace.stableSubordinator_density_gevrey_truncation
-- status  : Proved
-- author  : @Shiv__0
-- created : 2026-12-03T12:43:57.061066+00:00
-- url     : https://prove2.me/theorems/c70c6cd2-7344-5d3b-9c65-9ea981ad7adb
-- title:
--   Truncated Pollard asymptotic bound for the $(\alpha/2)$-stable subordinator density ($1 < \alpha < 2$)
-- statement:
--   Let $\alpha \in (1, 2)$, let $\mu$ be the one-sided $(\alpha/2)$-stable subordinator probability measure on $(0, \infty)$ characterized by $\int_0^\infty e^{-\lambda u}\,d\mu(u) = e^{-\lambda^{\alpha/2}}$ for all $\lambda \ge 0$, and let $p : \mathbb{R} \to \mathbb{R}$ denote its Fourier-inversion density
--
--   $$
--   p(u) = \frac{1}{\pi}\operatorname{Re} \int_0^\infty \exp\!\left(-i\eta u - \eta^{\alpha/2} e^{-i\pi\alpha/4}\right) d\eta.
--   $$
--
--   Then there exist constants $C, B > 0$ (depending only on $\alpha$) such that for every truncation order $M \in \mathbb{N}$ (including $M = 0$) and every $u > 0$,
--
--   $$
--   \left|p(u) - \sum_{m=1}^{M} \frac{(-1)^m}{m!\,\Gamma\!\left(-\frac{m\alpha}{2}\right)}\,u^{-(1 + m\alpha/2)}\right| \le C\,B^{M+1}\,\frac{\Gamma\!\left(1 + \frac{(M+1)\alpha}{2}\right)}{(M+1)!}\,u^{-(1 + (M+1)\alpha/2)}.
--   $$
--
--   This uniform truncated asymptotic estimate for $p(u)$ as $u \to \infty$ provides the 1D analytic kernel needed to derive the fixed-$M$ Gevrey remainder bound for fractional torus heat traces when $1 < \alpha < 2$.
--
--   **Formalization Note** For $M = 0$, the sum over `Finset.Icc 1 0` is empty and equals $0$. Under the total real Gamma convention ($\Gamma(x) = 0$ at non-positive integers and division by zero returning $0$), summands with $m\alpha/2 \in \mathbb{Z}_{\ge 1}$ vanish cleanly.
-- source:
--   Pollard 1946 (Bull. AMS 52, 908-910); supporting lemma for Open Problem target (Part 4, divergent regime, Claim 4)

import Definitions.hex_af.hex_2d.Def_FractionalTorusHeatTrace_Lattice
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

set_option autoImplicit false

open MeasureTheory

namespace FractionalTorusHeatTrace

theorem stableSubordinator_density_gevrey_truncation
    (α : ℝ) (hα1 : 1 < α) (hα2 : α < 2)
    (μ : Measure ℝ) (hμ : IsStableSubordinatorMeasure α μ) :
    let p : ℝ → ℝ := fun u =>
      (1 / Real.pi) *
        (∫ η in Set.Ioi (0 : ℝ),
          Complex.exp (-Complex.I * (η : ℂ) * (u : ℂ) -
            ((η ^ (α / 2) : ℝ) : ℂ) *
              Complex.exp (-Complex.I * ((Real.pi * α / 4 : ℝ) : ℂ)))).re
    ∃ C B : ℝ, 0 < C ∧ 0 < B ∧ ∀ (M : ℕ) (u : ℝ), 0 < u →
      |p u - ∑ m ∈ Finset.Icc 1 M,
        ((-1 : ℝ) ^ m / ((m.factorial : ℝ) * Real.Gamma (-((m : ℝ) * (α / 2))))) *
          u ^ (-(1 + (m : ℝ) * (α / 2)))| ≤
        C * B ^ (M + 1) *
          (Real.Gamma (1 + ((M + 1 : ℕ) : ℝ) * (α / 2)) / (((M + 1).factorial : ℝ))) *
          u ^ (-(1 + ((M + 1 : ℕ) : ℝ) * (α / 2))) := by sorry

end FractionalTorusHeatTrace
