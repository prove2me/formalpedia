-- Prove2me | Theorems.hex_83.hex_5a.Thm_FoundationsML_ModelSelection_convex_phi_classification_calibrated_of_deriv_pos
-- name    : FoundationsML.ModelSelection.convex_phi_classification_calibrated_of_deriv_pos
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T07:09:48.541021+00:00
-- url     : https://prove2.me/theorems/835aa620-71a1-5960-84c0-dc878e9ae1a0
-- title:
--   Convex $\Phi$ with $\Phi'(0)>0$ is classification-calibrated
-- statement:
--   Convex surrogate losses with positive slope at the origin are classification-calibrated: minimizing the pointwise surrogate risk never selects the wrong sign.
--
--   Let $\Phi:\mathbb R\to\mathbb R$ be convex and differentiable at $0$ with $\Phi'(0)>0$. Examples are the exponential, logistic, square and squared hinge losses of Section 4.7, in the book's convention $\Phi(-yh(x))$. Let $\eta(x)\in[0,1]$, and write
--   $$L_\Phi(x,u)=\eta(x)\Phi(-u)+(1-\eta(x))\Phi(u)$$
--   for the pointwise $\Phi$-risk of the score $u$.
--
--   1. If $\eta(x)>\frac12$, there is $u_0>0$ with $L_\Phi(x,u_0)<L_\Phi(x,0)$. Moreover $L_\Phi(x,0)\le L_\Phi(x,u)$ for every $u\le0$.
--   2. If $\eta(x)<\frac12$, there is $u_0<0$ with $L_\Phi(x,u_0)<L_\Phi(x,0)$. Moreover $L_\Phi(x,0)\le L_\Phi(x,u)$ for every $u\ge0$.
--
--   Consequently, whenever $\eta(x)\ne\frac12$,
--   $$\inf_{u:\ u(2\eta(x)-1)\le0}L_\Phi(x,u)\ >\ \inf_{u\in\mathbb R}L_\Phi(x,u).$$
--   Scores whose sign disagrees with the Bayes classifier are uniformly suboptimal for the surrogate risk. This is the classification-calibration property of Bartlett, Jordan and McAuliffe. It underlies the conclusion of Theorem 4.7 that small excess $\Phi$-risk forces small excess classification error.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning, 2nd ed., MIT Press 2018, Section 4.7 (pp. 73-77), Theorem 4.7; P. L. Bartlett, M. I. Jordan, J. D. McAuliffe, Convexity, classification, and risk bounds, JASA 101 (2006), Theorem 6

import Mathlib
import Definitions.hex_d4.hex_25.Def_FoundationsML_ModelSelection_BayesScore
import Definitions.hex_54.hex_ad.Def_FoundationsML_ModelSelection_PhiLossPointwise
import Definitions.hex_c8.hex_a2.Def_FoundationsML_ModelSelection_ExpectedPhiLoss
import Definitions.hex_40.hex_e9.Def_FoundationsML_ModelSelection_ScoringRisk

open MeasureTheory

namespace FoundationsML.ModelSelection

/-- Classification calibration of convex surrogates (Mohri, Rostamizadeh & Talwalkar, *Foundations
of Machine Learning*, 2nd ed., 2018, Section 4.7, pp. 73–77; Bartlett, Jordan & McAuliffe 2006,
Theorem 6): if `Φ` is convex and differentiable at `0` with `Φ'(0) > 0`, then at every `x` with
`η(x) ≠ 1/2` the pointwise Φ-risk restricted to scores of the wrong sign is bounded below by its
value at `0`, which is strictly larger than the value at some score of the correct sign. -/
theorem convex_phi_classification_calibrated_of_deriv_pos {X : Type*} (η : X → ℝ) (Φ : ℝ → ℝ)
    (hΦconv : ConvexOn ℝ Set.univ Φ) (d : ℝ) (hd : HasDerivAt Φ d 0) (hdpos : 0 < d)
    (x : X) (hη : η x ∈ Set.Icc (0 : ℝ) 1) :
    (1 / 2 < η x →
      (∃ u₀ > 0, PhiLossPointwise η Φ x u₀ < PhiLossPointwise η Φ x 0) ∧
      ∀ u ≤ 0, PhiLossPointwise η Φ x 0 ≤ PhiLossPointwise η Φ x u) ∧
    (η x < 1 / 2 →
      (∃ u₀ < 0, PhiLossPointwise η Φ x u₀ < PhiLossPointwise η Φ x 0) ∧
      ∀ u ≥ 0, PhiLossPointwise η Φ x 0 ≤ PhiLossPointwise η Φ x u) := by sorry

end FoundationsML.ModelSelection
