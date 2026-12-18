-- Prove2me | Theorems.hex_b8.hex_bf.Thm_SelectiveDisclosure_proposition_1_degenerate
-- name    : SelectiveDisclosure.proposition_1_degenerate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T03:12:12.69149+00:00
-- url     : https://prove2.me/theorems/b8bf9f89-459f-5787-b30a-94fbb92c9b63
-- title:
--   Proposition 1.2: degenerate type distribution gives at least $\bar V(\pi_0)$
-- statement:
--   Let $(\Theta, A, \pi_0, u^s, u^r)$ be an environment satisfying Assumptions 1 and 2, and let $p\in\Delta(\mathbb N)$ be a **degenerate** type distribution, $p=\delta_n$ for some $n\in\mathbb N$, so that the receiver knows the sender can conduct exactly $n$ additional experiments. Then in every PEBE $(\sigma^s,\alpha,\nu)$ the sender's ex ante payoff is at least the commitment payoff:
--
--   $$
--   \bar V(\pi_0)\;\le\;\mathbb E\big[u^s(a)\big].
--   $$
--
--   Together with the upper bound $\mathbb E[u^s(a)]\le\bar V(\pi_0)$, which holds in every PEBE for every $p$ (Proposition 1, first part), this is the second statement of Proposition 1: for degenerate $p$ the sender's payoff equals $\bar V(\pi_0)$ in every PEBE.
--
--   The bound comes from a deviation. With $p=\delta_n$ the sender can approximate an optimal experiment by one with finitely many posteriors and strict receiver incentives (Assumption 1), then run $n$ uninformative experiments and disclose everything. The receiver's belief at such a full-length history is forced to be the naive belief (Lemma 2, third part).
-- source:
--   Dai, Fudenberg and Pei, Bayesian Persuasion with Selective Disclosure, arXiv:2601.05914v1, Proposition 1 (second statement), p. 9 (PDF 10); proof in Appendix C, p. 24 (PDF 25)

import Mathlib
import Definitions.hex_84.hex_8e.Def_SelectiveDisclosure_IsPEBE
import Definitions.hex_08.hex_b1.Def_SelectiveDisclosure_Belief
import Definitions.hex_84.hex_84.Def_SelectiveDisclosure_IsProductOpen

namespace SelectiveDisclosure

theorem proposition_1_degenerate {Θ A : Type*} [Fintype Θ] [DecidableEq Θ] [Fintype A]
    [Nonempty A] (E : Environment Θ A) (hA1 : E.Assumption1) (hA2 : E.Assumption2) :
    ∀ p : PMF ℕ, IsDegenerate p → ∀ (σs : SenderStrategy Θ) (α : ReceiverStrategy Θ A)
      (ν : ConditionalLaw (Play Θ)), IsPEBE E p σs α ν → E.Vbar ≤ senderPayoff E p σs α := by sorry

end SelectiveDisclosure
