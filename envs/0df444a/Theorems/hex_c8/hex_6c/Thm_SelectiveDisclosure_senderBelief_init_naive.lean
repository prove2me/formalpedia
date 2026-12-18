-- Prove2me | Theorems.hex_c8.hex_6c.Thm_SelectiveDisclosure_senderBelief_init_naive
-- name    : SelectiveDisclosure.senderBelief_init_naive
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T05:40:08.553142+00:00
-- url     : https://prove2.me/theorems/c86c1ab6-d449-521d-a78a-c1e8bd1e65a8
-- title:
--   Sender's belief after an initial experiment is the naive posterior
-- statement:
--   Consider the selective-disclosure game with environment $(\Theta,A,\pi_0,u^s,u^r)$ and type distribution $p\in\Delta(\mathbb N)$. Let $\nu$ be a conditional probability system on the feasible plays that is induced by a sender strategy $\sigma^s$ (conditions 2-3 of the PEBE definition). Fix an initial pair $(\sigma_0,s_0)$, consisting of an experiment and one of its outcomes, and a type $t$ such that the sender's experimenting information set $(t,[(\sigma_0,s_0)])$ contains a feasible play.
--
--   Then for every state $\theta$, the sender's belief at that information set is the naive posterior:
--
--   $$
--   \mu\big(\theta \,\big|\, t,[(\sigma_0,s_0)]\big)\;=\;\hat\pi_{[(\sigma_0,s_0)]}(\theta)\;=\;\frac{\pi_0(\theta)\,\sigma_0(s_0\mid\theta)}{\sum_{\theta'}\pi_0(\theta')\,\sigma_0(s_0\mid\theta')}.
--   $$
--
--   This holds whether the initial experiment is on or off the equilibrium path. After an off-path initial experiment the CPS cannot use Bayes' rule on the path. Instead the odds conditions at the initial node pin the sender's continuation belief. This belief is what the sender's sequential-rationality condition uses in every continuation game after a deviation to another initial experiment. It is therefore an ingredient of any existence argument (Theorem 1, Theorem 3, footnote 10).
--
--   **Formalization Note.** `senderBelief ν p t h θ` is $\nu(\text{node}(\theta,t,h)\mid \text{senderInfo}(t,h))$. The hypothesis that the information set is nonempty excludes types with $p(t)=0$ and outcomes $s_0$ of probability zero in every state.
-- source:
--   arXiv:2601.05914v1 (Bayesian Persuasion with Selective Disclosure), Section 2 (p. 7) and Appendix A, Definition 3 (pp. 20-21): consistency conditions 2-3 of the PEBE; used in the existence arguments (Theorem 1, footnote 10, Theorem 3)

import Mathlib
import Definitions.hex_84.hex_8e.Def_SelectiveDisclosure_IsPEBE
import Definitions.hex_08.hex_b1.Def_SelectiveDisclosure_Belief

namespace SelectiveDisclosure

theorem senderBelief_init_naive {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]
    (E : Environment Θ A) (p : PMF ℕ) (σs : SenderStrategy Θ) (ν : ConditionalLaw (Play Θ))
    (hν : IsCPS p ν) (hind : IsInduced E p σs ν) (σ₀ : Experiment Θ) (s₀ : ℕ) (t : ℕ)
    (hSI : (Play.senderInfo p t [(σ₀, s₀)]).Nonempty) (θ : Θ) :
    senderBelief ν p t [(σ₀, s₀)] θ = naiveBelief E [(σ₀, s₀)] θ := by sorry

end SelectiveDisclosure
