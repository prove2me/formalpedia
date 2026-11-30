-- Prove2me | Theorems.hex_93.hex_89.Thm_FoundationsML_MultiClass_margin_bound_uniform_over_theta_dyadic
-- name    : FoundationsML.MultiClass.margin_bound_uniform_over_theta_dyadic
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:03:05.621173+00:00
-- url     : https://prove2.me/theorems/93895af6-5ec5-53ba-bbab-ac1a77df068e
-- title:
--   Margin bound for all $\theta$ via a dyadic union bound (Schapire–Singer, Eqs. (B.6)–(B.7))
-- statement:
--   This is the step that makes the generalization-error bound hold simultaneously for all margins $\theta$, from the end of the proof of Theorem 8 in Schapire and Singer, *Improved boosting algorithms using confidence-rated predictions*, Machine Learning 37(3), 1999, Appendix B, Eqs. (B.6)–(B.7). It is stated abstractly, so it applies to any family of single-margin high-probability bounds.
--
--   **Setting.**
--
--   1. $(\Omega,\mu)$ is a probability space (the random training set).
--   2. For each sample $\omega$ and each index $i$ (a weighted average $f$), $F(\omega,i)$ is the quantity to be bounded (the true margin error $\Pr_{\mathcal D}[yf(x)\le0]$).
--   3. $P(\omega,i,\theta)$ is nondecreasing in $\theta$ (the empirical margin distribution $\Pr_S[yf(x)\le\theta]$).
--   4. $\varepsilon(\theta,\delta')$ is a deviation term that is nonincreasing in both $\theta>0$ and $\delta'>0$.
--   5. For every $\theta>0$ and $\delta'>0$, the set $G(\theta,\delta')$ of samples on which $F(\omega,i)\le P(\omega,i,\theta)+\varepsilon(\theta,\delta')$ for all $i$ satisfies $\mu(G(\theta,\delta')^{c})\le\delta'$ (Eq. (B.6)).
--
--   **Statement.** For every $\delta>0$, with probability at least $1-\delta$ over $\omega$, for all $\theta\in(0,1]$ and all $i$,
--   $$
--   F(\omega,i)\le P(\omega,i,\theta)+\varepsilon\Big(\frac\theta2,\frac{\delta\theta}4\Big).
--   $$
--
--   The proof applies the single-margin bound at the dyadic margins $\theta'\in\{1/2,1/4,\dots\}$ with confidence $\delta\theta'/2$. Since these confidences sum to $\delta$, a union bound and the choice $\theta/2\le\theta'\le\theta$ complete the argument. No measurability is required: the conclusion is stated for the outer measure of the good set, which suffices because countable subadditivity holds for arbitrary sets.
--
--   **Formalization Note.** Probabilities are `Measure.real`. The source states the final step for every $\theta>0$. A dyadic $\theta'\le1$ with $\theta/2\le\theta'\le\theta$ exists only for $\theta\le2$, and for $[-1,1]$-valued hypotheses margins above $1$ are trivial. Accordingly the statement is given for $\theta\in(0,1]$, using the dyadic grid $\{2^{-j}:j\ge1\}$.
-- source:
--   Schapire, Singer, Improved boosting algorithms using confidence-rated predictions, Machine Learning 37(3):297-336, 1999 (https://link.springer.com/article/10.1023/A:1007614523901), p. 40, Appendix B, proof of Theorem 8, Eqs. (B.6)-(B.7) and the following paragraph (stated for theta in (0,1])

import Mathlib

namespace FoundationsML.MultiClass

open MeasureTheory in
theorem margin_bound_uniform_over_theta_dyadic {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Ω → ι → ℝ) (P : Ω → ι → ℝ → ℝ) (ε : ℝ → ℝ → ℝ) (G : ℝ → ℝ → Set Ω)
    (hG : ∀ θ δ', 0 < θ → 0 < δ' → μ.real (G θ δ')ᶜ ≤ δ')
    (hGsub : ∀ θ δ', ∀ ω ∈ G θ δ', ∀ i, F ω i ≤ P ω i θ + ε θ δ')
    (hP : ∀ ω i, Monotone (P ω i))
    (hε : ∀ θ₁ θ₂ d₁ d₂, 0 < θ₁ → θ₁ ≤ θ₂ → 0 < d₁ → d₁ ≤ d₂ → ε θ₂ d₂ ≤ ε θ₁ d₁)
    (δ : ℝ) (hδ : 0 < δ) :
    1 - δ ≤ μ.real {ω | ∀ θ, 0 < θ → θ ≤ 1 → ∀ i,
      F ω i ≤ P ω i θ + ε (θ / 2) (δ * θ / 4)} := by sorry

end FoundationsML.MultiClass
