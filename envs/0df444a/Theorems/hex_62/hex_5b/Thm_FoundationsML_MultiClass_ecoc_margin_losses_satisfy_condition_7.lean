-- Prove2me | Theorems.hex_62.hex_5b.Thm_FoundationsML_MultiClass_ecoc_margin_losses_satisfy_condition_7
-- name    : FoundationsML.MultiClass.ecoc_margin_losses_satisfy_condition_7
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T09:50:13.925057+00:00
-- url     : https://prove2.me/theorems/625b30d1-e4aa-55c7-9956-97d472eb3eb4
-- title:
--   Section 2 margin losses satisfy $\frac{L(z)+L(-z)}{2}\ge L(0)>0$ (Allwein et al., Eq. (7))
-- statement:
--   This records condition (7) of Allwein, Schapire and Singer (2000) for the loss functions of their Section 2.
--
--   The training-error analysis of loss-based decoding (their Theorem 1 and Corollary 2) assumes only that the margin loss $L:\mathbb R\to\mathbb R$ satisfies
--   $$\frac{L(z)+L(-z)}{2}\;\ge\;L(0)\;>\;0\qquad\text{for all }z\in\mathbb R.\tag{7}$$
--   The paper remarks that (7) holds whenever $L$ is convex with $L(0)>0$, and that all the loss functions of Section 2 satisfy it.
--
--   **Statement.**
--   1. Every convex $L:\mathbb R\to\mathbb R$ with $L(0)>0$ satisfies (7).
--   2. The hinge loss $L(z)=\max(0,1-z)$ of support-vector machines satisfies (7), with $L(0)=1$.
--   3. The exponential loss $L(z)=e^{-z}$ of AdaBoost satisfies (7), with $L(0)=1$.
--   4. The square loss $L(z)=(1-z)^2$ of regression satisfies (7), with $L(0)=1$.
--   5. The logistic loss $L(z)=\ln(1+e^{-2z})$ of logistic regression and LogitBoost satisfies (7), with $L(0)=\ln2$.
--
--   These are exactly the hypotheses needed to apply the loss-based decoding bound "training error $\le \ell\bar\varepsilon/(\rho L(0))$" to SVMs, AdaBoost, regression and logistic regression.
--
--   **Formalization Note.** Each loss is written out explicitly in the five conjuncts, with $L(-z)$ and $L(0)$ obtained by substituting $-z$ and $0$ into its formula.
-- source:
--   Allwein, Schapire, Singer 2000, Reducing Multiclass to Binary: A Unifying Approach for Margin Classifiers, JMLR 1:113-141, https://www.jmlr.org/papers/volume1/allwein00a/allwein00a.pdf, Section 4, Eq. (7), p. 120 ('this property holds if L is convex ... all of the loss functions in Section 2 satisfy this property'); losses of Section 2, pp. 115-117

import Mathlib

namespace FoundationsML.MultiClass

theorem ecoc_margin_losses_satisfy_condition_7 :
    (∀ L : ℝ → ℝ, ConvexOn ℝ Set.univ L → 0 < L 0 → ∀ z : ℝ, (L z + L (-z)) / 2 ≥ L 0 ∧ L 0 > 0) ∧
    (∀ z : ℝ, (max 0 (1 - z) + max 0 (1 - -z)) / 2 ≥ max 0 (1 - 0) ∧ max (0 : ℝ) (1 - 0) > 0) ∧
    (∀ z : ℝ, (Real.exp (-z) + Real.exp (- -z)) / 2 ≥ Real.exp (-0) ∧ Real.exp (-0) > 0) ∧
    (∀ z : ℝ, ((1 - z) ^ 2 + (1 - -z) ^ 2) / 2 ≥ (1 - 0) ^ 2 ∧ ((1 : ℝ) - 0) ^ 2 > 0) ∧
    (∀ z : ℝ, (Real.log (1 + Real.exp (-2 * z)) + Real.log (1 + Real.exp (-2 * -z))) / 2 ≥
        Real.log (1 + Real.exp (-2 * 0)) ∧ Real.log (1 + Real.exp (-2 * 0)) > 0) := by sorry

end FoundationsML.MultiClass
