-- Prove2me | Theorems.hex_b1.hex_49.Thm_SelectiveDisclosure_exists_induced_cps
-- name    : SelectiveDisclosure.exists_induced_cps
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T06:49:55.78975+00:00
-- url     : https://prove2.me/theorems/b1496277-ea28-5f86-bcca-9f1e127bbf3f
-- title:
--   Every well-formed sender strategy induces a conditional probability system
-- statement:
--   Let $(\Theta, A, \pi_0, u^s, u^r)$ be an environment of the selective-disclosure game, $p \in \Delta(\mathbb N)$ a type distribution and $\sigma^s$ a behavioural sender strategy whose disclosure choices are well formed: whenever $\sigma^s$ assigns positive probability to disclosing the index set $D$ after a sender history $h$ of length $k$, then $D \subseteq \{1, \dots, k-1\}$.
--
--   Then there is a conditional probability system $\nu$ on the feasible plays (an all-set CPS in the sense of footnote 8 and Appendix A of the paper) that is **induced** by $\sigma^s$: nature draws $(\theta, t)$ with probability $\pi_0(\theta)p(t)$, every action at every node is taken with the strategy's probability, every experiment outcome occurs with its likelihood $\sigma(s\mid\theta)$, and at every sender information set the odds between two nodes after a common action and outcome equal the prior odds times the likelihood ratio (conditions 2 and 3 of Definition 3):
--
--   $$
--   \exists\, \nu:\quad \nu \text{ is a CPS on } \Omega \quad\text{and}\quad \nu \text{ is induced by } \sigma^s .
--   $$
--
--   This is the existence half of consistency for extended assessments: every strategy profile can be completed by beliefs that obey Bayes' rule wherever possible, including at histories reached with probability zero. It is the first step in constructing any PEBE: one designs the sender strategy, takes an induced CPS, reads off the beliefs, and then checks sequential rationality.
--
--   **Formalization Note.** The CPS is built lexicographically. Each feasible play is labelled by its deviation signature (the positions and actions at which the strategy assigns probability zero); classes are ranked first by the number of deviations; within a class, the weight of a play is its probability under the strategy that plays the signature's deviations and otherwise follows $\sigma^s$. The well-formedness hypothesis is necessary: a disclosure outside $\{1,\dots,k-1\}$ leads to no feasible play, so no CPS could give it positive probability.
-- source:
--   Dai, Fudenberg, Pei, Bayesian Persuasion with Selective Disclosure, arXiv:2601.05914v1, Section 2 footnote 8 (p. 7) and Appendix A, Definition 3 (pp. 20-21): consistency (conditions 2-3) of extended assessments; existence of an induced CPS used implicitly in all equilibrium constructions (Proposition 1, Theorems 1 and 3).

import Mathlib
import Definitions.hex_84.hex_8e.Def_SelectiveDisclosure_IsPEBE

namespace SelectiveDisclosure

theorem exists_induced_cps {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]
    (E : Environment Θ A) (p : PMF ℕ) (σs : SenderStrategy Θ)
    (hwf : ∀ t hs D, σs.disclose t hs D ≠ 0 → D ⊆ Finset.Icc 1 (hs.length - 1)) :
    ∃ ν : ConditionalLaw (Play Θ), IsCPS p ν ∧ IsInduced E p σs ν := by sorry

end SelectiveDisclosure
