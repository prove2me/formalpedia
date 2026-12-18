-- Prove2me | Theorems.hex_8d.hex_f5.Thm_UnanimousConsent_theorem_5_b
-- name    : UnanimousConsent.theorem_5_b
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T08:01:57.206837+00:00
-- url     : https://prove2.me/theorems/8df54ac4-1d47-5cd9-b3f5-0ab16e0707d7
-- title:
--   Theorem 5(b): an optimal menu of one threshold test and at most two interval tests
-- statement:
--   This is part (b) of Theorem 5 (value of screening), in the Section 5 case: the state $\theta\in\Theta=[-1,1]$ has an atomless prior $G$ with mean $\mathbb E[\theta]$, the principal's payoff from a launched project is $u(\theta)=\theta$, and a type-$\lambda$ agent's payoff is $v(\theta,\lambda)=\lambda-\theta$ with $\lambda>0$. The type is private with distribution $F$, and the principal may offer a menu of tests (a screening mechanism: a test and a proposal set for every reported type, trustworthy for the principal and incentive compatible for the agent).
--
--   Suppose some types are ex-ante optimistic with positive probability:
--
--   $$\Pr_{\lambda\sim F}\big[\lambda\ge \mathbb E[\theta]\big]>0 .$$
--
--   Then it is optimal to offer a menu of at most three tests: one threshold test plus zero, one or two interval tests. Precisely, there is an optimal screening mechanism, a threshold $\hat\theta$ and a set $I$ of at most two intervals $[a,b]$ with $a<b$ such that
--
--   1. every type $\lambda\in\Lambda$ is assigned the deterministic binary test $t_{\Theta_1}$ with $\Theta_1$ either the threshold set $\Theta\cap[\hat\theta,1]$ or one of the interval sets $\Theta\cap[a,b]$, $(a,b)\in I$;
--   2. the threshold test is assigned to at least one type;
--   3. after the test assigned to $\lambda$, the principal proposes only after the proposal signal, i.e. only at the posterior $G(\cdot\mid\Theta_1)$.
--
--   **Formalization Note** This is the second conjunct of the platform statement `UnanimousConsent.theorem_5`, stated separately so that parts (a) and (b) can be proved independently. As in the parent statement, existence of an optimal mechanism is part of the claim.
-- source:
--   Li and Xu, Learning and Communication Towards Unanimous Consent, arXiv:2405.18521v3, https://arxiv.org/abs/2405.18521, p. 19, Theorem 5(b); proof in Appendix A.7, pp. 34-37

import Mathlib
import Definitions.hex_e2.hex_58.Def_UnanimousConsent_Model
import Definitions.hex_9d.hex_89.Def_UnanimousConsent_Tests
import Definitions.hex_5d.hex_ec.Def_UnanimousConsent_Outcomes
import Definitions.hex_c8.hex_7c.Def_UnanimousConsent_Shapes
import Definitions.hex_75.hex_c9.Def_UnanimousConsent_Screening

open MeasureTheory Set

namespace UnanimousConsent
theorem theorem_5_b (E : Env) (hE : E.Standing) (h5 : E.IsSec5)
    (hF : 0 < E.F (Ici (priorMean E.G))) :
    ∃ M : Mechanism, M.IsOptimal E ∧
      ∃ (t : ℝ) (I : Finset (ℝ × ℝ)), I.card ≤ 2 ∧ (∀ ab ∈ I, ab.1 < ab.2) ∧
        (∃ l ∈ E.Λ, M.τ l = detTest E.G (thresholdSet t)) ∧
        ∀ l ∈ E.Λ, ∃ Θ₁ : Set ℝ,
          (Θ₁ = thresholdSet t ∨ ∃ ab ∈ I, Θ₁ = intervalSet ab.1 ab.2) ∧
          M.τ l = detTest E.G Θ₁ ∧ M.P l ⊆ {condPost E.G Θ₁} := by sorry
end UnanimousConsent
