-- Prove2me | Theorems.hex_8b.hex_71.Thm_UnanimousConsent_theorem_5_a
-- name    : UnanimousConsent.theorem_5_a
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:01:57.235803+00:00
-- url     : https://prove2.me/theorems/8b71e033-bb54-5326-8ecf-716eed7c3b98
-- title:
--   Theorem 5(a): no launch under screening when all types are pessimistic
-- statement:
--   This is part (a) of Theorem 5 (value of screening), in the Section 5 case: the state $\theta\in\Theta=[-1,1]$ has an atomless prior $G$ with mean $\mathbb E[\theta]$, the principal's payoff from a launched project is $u(\theta)=\theta$, and a type-$\lambda$ agent's payoff is $v(\theta,\lambda)=\lambda-\theta$ with $\lambda>0$. The type $\lambda$ is private and has distribution $F$; the principal offers a screening mechanism, i.e. assigns to every reported type a test together with the set of posteriors after which she proposes, subject to trustworthiness for the principal (who knows the reported type) and truthful reporting by the agent.
--
--   Suppose every type is ex-ante pessimistic almost surely:
--
--   $$\Pr_{\lambda\sim F}\big[\lambda\ge \mathbb E[\theta]\big]=0 .$$
--
--   Then:
--
--   1. under every admissible screening mechanism, for $F$-almost every type $\lambda$ the set of posteriors $\psi$ after which the principal proposes and the type-$\lambda$ agent accepts (i.e. $\mathbb E_{\psi}[\lambda-\theta]\ge 0$) has probability $0$, so the project is launched with probability $0$;
--   2. offering the single test $t_{\emptyset}$ (proposal set $\Theta_1^*=\emptyset$) to every type, without proposals, is an optimal screening mechanism.
--
--   This is the screening analogue of Proposition 1: a proposal always makes a pessimistic agent more pessimistic, so no menu of tests can achieve a launch.
--
--   **Formalization Note** This is the first conjunct of the platform statement `UnanimousConsent.theorem_5`, stated separately so that parts (a) and (b) can be proved independently.
-- source:
--   Li and Xu, Learning and Communication Towards Unanimous Consent, arXiv:2405.18521v3, https://arxiv.org/abs/2405.18521, p. 19, Theorem 5(a); proof in Appendix A.7, p. 34

import Mathlib
import Definitions.hex_e2.hex_58.Def_UnanimousConsent_Model
import Definitions.hex_9d.hex_89.Def_UnanimousConsent_Tests
import Definitions.hex_5d.hex_ec.Def_UnanimousConsent_Outcomes
import Definitions.hex_c8.hex_7c.Def_UnanimousConsent_Shapes
import Definitions.hex_75.hex_c9.Def_UnanimousConsent_Screening

open MeasureTheory Set

namespace UnanimousConsent
theorem theorem_5_a (E : Env) (hE : E.Standing) (h5 : E.IsSec5)
    (hF : E.F (Ici (priorMean E.G)) = 0) :
    (∀ M : Mechanism, M.IsAdmissible E →
        ∀ᵐ l ∂E.F, M.τ l {ψ | ψ ∈ M.P l ∧ 0 ≤ agentGain E.v l ψ} = 0) ∧
      (constMechanism (detTest E.G ∅) ∅).IsOptimal E := by sorry
end UnanimousConsent
