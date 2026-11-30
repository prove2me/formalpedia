-- Prove2me | Theorems.hex_70.hex_5e.Thm_FoundationsML_ModelSelection_phi_bayes_solution_measurable_selection
-- name    : FoundationsML.ModelSelection.phi_bayes_solution_measurable_selection
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:17:40.705132+00:00
-- url     : https://prove2.me/theorems/705ee51c-b42a-4004-9ae6-83983e7ac241
-- title:
--   A measurable $\Phi$-Bayes solution $h^*_\Phi$ exists
-- statement:
--   A measurable $\Phi$-Bayes solution exists (Section 4.7).
--
--   Let $\Phi:\mathbb R\to\mathbb R$ be convex and non-decreasing. Let $\eta:\mathcal X\to(0,1)$ be measurable, where $\eta(x)=\mathbb P[y=+1\mid x]$. Recall
--   $$L_\Phi(x,u)=\eta(x)\Phi(-u)+(1-\eta(x))\Phi(u).$$
--   Assume that for every $t\in(0,1)$ the convex function $u\mapsto t\Phi(-u)+(1-t)\Phi(u)$ attains its minimum on $\mathbb R$. This holds, for example, for the hinge, exponential, logistic, square and squared hinge losses. Then there exists a **measurable** function $h^*_\Phi:\mathcal X\to\mathbb R$ such that
--   $$L_\Phi\big(x,h^*_\Phi(x)\big)\le L_\Phi(x,u)\qquad\text{for all }x\in\mathcal X,\ u\in\mathbb R.$$
--
--   Section 4.7 defines $h^*_\Phi(x)$ as an arbitrary minimizer of $u\mapsto L_\Phi(x,u)$ and sets $\mathcal L^*_\Phi=\mathbb E_{(x,y)\sim D}[\Phi(-yh^*_\Phi(x))]$. That expectation only makes sense, and only equals the optimal $\Phi$-loss over measurable scoring functions, if the arbitrary pointwise choices can be made measurably in $x$. This theorem provides such a choice.
--
--   **Formalization Note** The book also allows $h^*_\Phi(x)=\pm\infty$ when $\eta(x)\in\{0,1\}$. Here $\eta$ takes values in the open interval $(0,1)$ and minimizers are assumed to exist in $\mathbb R$.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.7, definition of the Bayes solution h*_Phi and of L*_Phi (p. 75)

import Mathlib
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise

namespace FoundationsML.ModelSelection

/-- The Φ-Bayes solution `h*_Φ` can be chosen measurable (Mohri, Rostamizadeh & Talwalkar,
*Foundations of Machine Learning*, 2nd ed., 2018, Section 4.7, p. 75, definition of `h*_Φ` and
`L*_Φ`): for convex non-decreasing `Φ` and measurable `η` with values in `(0,1)`, if the
pointwise problem `min_u η Φ(−u) + (1 − η) Φ(u)` has a minimizer for every `η ∈ (0,1)`, then
there is a measurable `h*_Φ : X → ℝ` with `L_Φ(x, h*_Φ(x)) = min_u L_Φ(x,u)` for every `x`. -/
theorem phi_bayes_solution_measurable_selection {X : Type*} [MeasurableSpace X] (η : X → ℝ) (hη_meas : Measurable η)
    (hη : ∀ x, η x ∈ Set.Ioo (0 : ℝ) 1) (Φ : ℝ → ℝ) (hΦ : ConvexOn ℝ Set.univ Φ)
    (hmono : Monotone Φ)
    (hex : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∃ u : ℝ, ∀ v : ℝ,
      t * Φ (-u) + (1 - t) * Φ u ≤ t * Φ (-v) + (1 - t) * Φ v) :
    ∃ g : X → ℝ, Measurable g ∧
      ∀ x u, PhiLossPointwise η Φ x (g x) ≤ PhiLossPointwise η Φ x u := by sorry

end FoundationsML.ModelSelection
