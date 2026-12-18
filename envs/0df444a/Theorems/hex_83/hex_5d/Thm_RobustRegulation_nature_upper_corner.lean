-- Prove2me | Theorems.hex_83.hex_5d.Thm_RobustRegulation_nature_upper_corner
-- name    : RobustRegulation.nature_upper_corner
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T03:43:42.849956+00:00
-- url     : https://prove2.me/theorems/835d64d8-bb7c-5bae-acf6-08ca65326fb0
-- title:
--   Nature's contraction toward the upper corner gives an $positive$-selected conditional mean
-- statement:
--   Let $\Theta=\prod_{i=1}^d[\underline\theta_i,\overline\theta_i]$ be the type rectangle of Kang's *Prices vs. Quantities: Robust Regulation*, with type law $F$ having a density $f$ that is strictly positive on $\Theta$ and zero outside, and let $\mu\ge0$. Write \overline\theta for the upper corner of $\Theta$ and, for a ratio $l\in(0,1]$, let
--   $$T_l(\theta)=\overline\theta+l\,(\theta-\overline\theta)$$
--   be the contraction of $\Theta$ toward that corner.
--
--   **Claim.** There is a conditional mean $m:\Theta\to\mathbb R_+$ (measurable, $F$-integrable, with $\mathbb E_F[m]=\mu$) in the positive-selection set, that is,
--   $$\mathbb E_F[(m-\mu)\phi]\ge 0\quad\text{for every bounded measurable coordinatewise nondecreasing }\phi,$$
--   such that for every $F$-a.e. strongly measurable $\phi:\Theta\to\mathbb R$, the composite $\phi\circ T_l$ is again $F$-a.e. strongly measurable and
--   $$\mathbb E_F[m(\theta)\phi(\theta)]=\mu\,\mathbb E_F\big[\phi(T_l(\theta))\big].$$
--
--   Concretely $m=\mu\,\frac{d(T_l)_\#F}{dF}$, which for $l=1/n$ is the paper's $m_n(\theta)=\mu n^d\frac{f(\overline\theta+n(\theta-\overline\theta))}{f(\theta)}\mathbf 1_{\theta\in B_n}$. Nature uses it to concentrate marginal externality on types near the upper corner; for a nondecreasing allocation $q$, the right-hand side converges to $\mu$ times the essential supremum of $q$ as $l\to0$.
--
--   **Formalization Note.** `InSelectionSet E μ .positive m` bundles membership in $\mathcal M_0$ (measurability, integrability, mean $\mu$) with the covariance inequality against every bounded measurable `MonotoneOn` test function on $\Theta$.
-- source:
--   Zi Yang Kang, Prices vs. Quantities: Robust Regulation, arXiv:2603.15832v2 (2026), Appendix A.2 (proof of Theorem 1'), printed p. 32 (PDF p. 33), sequence m_n, and Appendix A.3 (proof of Theorem 2'), printed p. 34 (PDF p. 35), where m_n is shown to lie in M_+. The paper uses l = 1/n; the statement allows any contraction ratio l in (0,1].

import Definitions.hex_28.hex_c9.Def_RobustRegulation_Core

set_option autoImplicit false

open MeasureTheory

namespace RobustRegulation
theorem nature_upper_corner (E : TypeEnvironment) (μ : ℝ) (hμ : 0 ≤ μ) (l : ℝ) (hl0 : 0 < l)
    (hl1 : l ≤ 1) :
    ∃ m : ConditionalMean E, InSelectionSet E μ .positive m ∧
      ∀ φ : TypeVector E.d → ℝ, AEStronglyMeasurable φ E.F →
        AEStronglyMeasurable (fun θ => φ (E.upper + l • (θ - E.upper))) E.F ∧
        ∫ θ, (m θ : ℝ) * φ θ ∂E.F = μ * ∫ θ, φ (E.upper + l • (θ - E.upper)) ∂E.F := by sorry
end RobustRegulation
