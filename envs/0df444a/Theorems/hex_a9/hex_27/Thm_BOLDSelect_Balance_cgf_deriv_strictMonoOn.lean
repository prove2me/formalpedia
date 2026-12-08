-- Prove2me | Theorems.hex_a9.hex_27.Thm_BOLDSelect_Balance_cgf_deriv_strictMonoOn
-- name    : BOLDSelect.Balance.cgf_deriv_strictMonoOn
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T13:03:36.693913+00:00
-- url     : https://prove2.me/theorems/a927fea5-0385-5420-b76c-8d2735469091
-- title:
--   Non-degenerate law: $\Psi'$ is strictly increasing on the interior of its domain
-- statement:
--   **Strict convexity of the cumulant generating function of a non-degenerate law.**
--
--   Let $F$ be a probability distribution on $\mathbb R$ that is not a point mass: $F(\mathbb R\setminus\{c\})>0$ for every $c\in\mathbb R$. Let $\Psi(\lambda)=\log\int e^{\lambda w}F(dw)$ be its cumulant generating function. Then the derivative $\Psi'$ is strictly increasing on the interior of the domain of $\Psi$:
--   $$l<l'\ \text{both interior}\quad\Longrightarrow\quad\Psi'(l)<\Psi'(l').$$
--
--   Equivalently, $\Psi$ is strictly convex there. The reason is that $\Psi''(l)$ is the variance of the exponentially tilted law $F_l(dw)\propto e^{lw}F(dw)$, and $F_l$ is not a point mass because it is equivalent to $F$. In the large-deviations analysis of p. 3370 of the paper, this property makes the rate function $I(u)=\sup_\gamma(\gamma u-\Psi(\gamma))$ strictly convex and differentiable along the tilted means, with $I'(\Psi'(l))=l$. It is used for uniqueness of the minimizer $u$ in (4) and its characterization by (9), and it is the non-degeneracy hypothesis in `pairwise_exact_rate_at_balance`.
--
--   **Formalization Note.** $\Psi$ is Mathlib's `cgf id F` and its domain is `integrableExpSet id F`. "Not a point mass" is stated as `∀ c, F {c}ᶜ ≠ 0`.
-- source:
--   Chen and Ryzhov, Balancing Optimal Large Deviations in Ranking and Selection, Proc. 2019 Winter Simulation Conference, pp. 3368-3379, https://www.informs-sim.org/wsc19papers/416.pdf, Section 2, p. 3370: the Gärtner–Ellis theorem applied to derive eq. (4) (strict convexity of the log-MGF, giving uniqueness of the minimizer in (4) characterized by (9))

import Mathlib

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace BOLDSelect.Balance

theorem cgf_deriv_strictMonoOn (F : Measure ℝ) [IsProbabilityMeasure F]
    (hnd : ∀ c : ℝ, F {c}ᶜ ≠ 0) :
    StrictMonoOn (deriv (cgf id F)) (interior (integrableExpSet id F)) := by sorry

end BOLDSelect.Balance
