-- Prove2me | Theorems.hex_9c.hex_83.Thm_UniformKIV_kernel_gluing
-- name    : UniformKIV.kernel_gluing
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:37:26.232794+00:00
-- url     : https://prove2.me/theorems/9c83e365-4d22-51c2-b819-b06fed846d95
-- title:
--   Gluing lemma for conditional couplings (simplified Strassen lemma, kernel form)
-- statement:
--   Let $U$ be a measurable space of parameters (for example the data), let $A$ and $B$ be standard Borel spaces carrying probability laws $\alpha$ and $\beta$, and let $Y$, $Y'$ be measurable spaces with $Y$ countably generated. Let $X:U\times A\to Y$ and $Z:B\to Y'$ be measurable maps. Suppose $\gamma$ is a Markov kernel from $U$ to $Y\times Y'$ such that for every $u\in U$ the law $\gamma(u)$ is a coupling of the image laws:
--
--   $$\gamma(u)\circ\pi_1^{-1}=\alpha\circ X(u,\cdot)^{-1},\qquad \gamma(u)\circ\pi_2^{-1}=\beta\circ Z^{-1}.$$
--
--   Then there is a Markov kernel $\kappa$ from $U$ to $A\times B$ such that for every $u$:
--
--   1. the first marginal of $\kappa(u)$ is $\alpha$ and the second marginal is $\beta$;
--   2. if $(a,b)\sim\kappa(u)$, then the pair $(X(u,a),Z(b))$ has law exactly $\gamma(u)$.
--
--   In words, a coupling of two image laws, chosen measurably in a parameter, lifts to a coupling of the underlying laws with the same parametric measurability. This is the construction behind the simplified Strassen lemma: if $X'$ has the same conditional law as $X$ and $(X',Y')$ is a coupling with $P\{d(X',Y')>\alpha\}\le\beta$, one obtains $Y$ with the conditional law of $Y'$ such that $P\{d(X,Y)>\alpha\}\le\beta$. In the bootstrap coupling, $a$ is the multiplier matrix, $b$ the Gaussian element of the Hilbert space, and $X$, $Z$ their finite-dimensional projections.
--
--   **Formalization Note.** Conditional laws given the data are encoded as kernels in the data variable $u$; the conclusion records the full joint law of $(X(u,a),Z(b))$, from which any probability bound for $\gamma(u)$ transfers to $\kappa(u)$.
-- source:
--   Singh and Vijaykumar, Kernel ridge regression inference, arXiv:2302.06578v4, https://arxiv.org/abs/2302.06578, Appendix E, Lemma E.6 (Simplified Strassen's lemma, p. 54) and Lemma E.5 (Monrad and Philipp 1991, Theorem 4); used in Lemma B.5 (Covariance alignment, p. 45) and Proposition B.1 (p. 46).

import Mathlib

open MeasureTheory ProbabilityTheory

theorem UniformKIV.kernel_gluing {U A B Y Y' : Type*} [MeasurableSpace U] [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace Y] [MeasurableSpace Y'] [StandardBorelSpace A]
    [StandardBorelSpace B] [Nonempty A] [Nonempty B] [MeasurableSpace.CountablyGenerated Y]
    (α : Measure A) [IsProbabilityMeasure α] (β : Measure B) [IsProbabilityMeasure β]
    (X : U → A → Y) (hX : Measurable (Function.uncurry X)) (Z : B → Y') (hZ : Measurable Z)
    (γ : Kernel U (Y × Y')) [IsMarkovKernel γ]
    (h1 : ∀ u, (γ u).map Prod.fst = α.map (X u)) (h2 : ∀ u, (γ u).map Prod.snd = β.map Z) :
    ∃ κ : Kernel U (A × B), IsMarkovKernel κ ∧ (∀ u, (κ u).map Prod.fst = α) ∧
      (∀ u, (κ u).map Prod.snd = β) ∧ ∀ u, (κ u).map (fun p => (X u p.1, Z p.2)) = γ u := by sorry
