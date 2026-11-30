-- Prove2me | Theorems.hex_ae.hex_ba.Thm_FoundationsML_ModelSelection_classification_calibrated_convex_phi_deriv_pos
-- name    : FoundationsML.ModelSelection.classification_calibrated_convex_phi_deriv_pos
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T07:51:24.046804+00:00
-- url     : https://prove2.me/theorems/aeba2ea7-a725-5ee7-b8b7-6c2083d9420e
-- title:
--   Calibrated convex $\Phi$ is differentiable at $0$ with $\Phi'(0)>0$
-- statement:
--   For convex surrogate losses, classification calibration forces differentiability at the origin with positive slope. This is the converse of `convex_phi_classification_calibrated_of_deriv_pos`.
--
--   Let $\Phi:\mathbb R\to\mathbb R$ be convex. For $p\in[0,1]$, write
--   $$L_p(u)=p\,\Phi(-u)+(1-p)\,\Phi(u)$$
--   for the pointwise $\Phi$-risk of the score $u$ when the conditional probability of the positive class is $p$; note $L_p(0)=\Phi(0)$. Suppose that $\Phi$ is **classification-calibrated** in the following sense: for every $p\in(\tfrac12,1]$, some score of the correct (positive) sign strictly improves on the score $0$,
--   $$\exists\,u_0>0:\qquad p\,\Phi(-u_0)+(1-p)\,\Phi(u_0)<\Phi(0).$$
--   Then $\Phi$ is differentiable at $0$ and
--   $$\Phi'(0)>0 .$$
--
--   Together with `convex_phi_classification_calibrated_of_deriv_pos`, this characterizes the convex surrogates usable in Theorem 4.7: a convex $\Phi$ (in the book's convention $\Phi(-yh(x))$) is classification-calibrated if and only if it is differentiable at $0$ with $\Phi'(0)>0$. In particular, a convex loss with a kink at the origin, such as $\Phi(u)=|u|$ or $\Phi(u)=\max(0,u)$, is not calibrated.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.7 (pp. 73-77), Theorem 4.7; P. L. Bartlett, M. I. Jordan, J. D. McAuliffe, Convexity, classification, and risk bounds, JASA 101 (2006), Theorem 6 (only-if direction)

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Converse of `convex_phi_classification_calibrated_of_deriv_pos` (Mohri, Rostamizadeh &
Talwalkar, *Foundations of Machine Learning*, 2nd ed., 2018, Section 4.7, pp. 73–77; Bartlett,
Jordan & McAuliffe 2006, Theorem 6): if a convex `Φ` is classification-calibrated, in the sense
that for every `p ∈ (1/2, 1]` some positive score `u₀` has
`p Φ(−u₀) + (1 − p) Φ(u₀) < Φ(0)`, then `Φ` is differentiable at `0` with `Φ'(0) > 0`. -/
theorem classification_calibrated_convex_phi_deriv_pos (Φ : ℝ → ℝ) (hΦconv : ConvexOn ℝ Set.univ Φ)
    (hcal : ∀ p : ℝ, 1 / 2 < p → p ≤ 1 → ∃ u₀ > 0, p * Φ (-u₀) + (1 - p) * Φ u₀ < Φ 0) :
    ∃ d > 0, HasDerivAt Φ d 0 := by sorry

end FoundationsML.ModelSelection
