-- Prove2me | Theorems.hex_8c.hex_d7.Thm_UnanimousConsent_section_6_2_pivotal
-- name    : UnanimousConsent.section_6_2_pivotal
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:51:32.95252+00:00
-- url     : https://prove2.me/theorems/8cd75964-128f-50b8-b595-5228158c05b8
-- title:
--   Section 6.2 pivotal-agent reduction — under unanimity, the multi-agent objective is J with F replaced by the law of min_i λ_i
-- statement:
--   **Section 6.2 pivotal-agent reduction.** As the agent's utility is monotone in $\lambda$, a lower-type agent's acceptance implies a higher type's; so the principal must convince the pivotal agent, the one with the lowest realized type $\lambda_{\text{pivotal}}=\min_{i\in I}\lambda_i$, whose distribution is $F_{\text{pivotal}}$. The problem $\max_{\Theta_1}\int_{\Theta_1}u\,dG\cdot\Pr[\int_{\Theta_1}v(\theta,\lambda_i)\,dG\ge0\ \forall i]$ becomes one with a single agent of type distribution $F_{\text{pivotal}}$.
--
--   Formally: for $n\ge1$ agents whose types have a joint law $Q$ with every $\lambda_i\in\Lambda$ a.s., (i) the environment with $F$ replaced by $F_{\text{pivotal}}$ satisfies the standing assumptions; and for every measurable $\Theta_1\subseteq\Theta$, (ii) $Q(\text{all agents accept})=F_{\text{pivotal}}\{\lambda\in\Lambda:\int_{\Theta_1}v(\theta,\lambda)\,dG\ge0\}$ and (iii) the multi-agent objective equals $J(\Theta_1)$ computed with $F_{\text{pivotal}}$.
--
--   Differences from the source:
--   - encoding: Θ = [−1, 1], G continuous with pdf g, u and v bounded with inf u < 0 < sup u and inf_θ v(θ, λ) < 0 < sup_θ v(θ, λ) → Env.Standing: G a probability measure on ℝ with G(ℝ ∖ Θ) = 0 and G ≪ Lebesgue; u bounded on Θ, v bounded on Θ × Λ, both measurable; some state with u < 0 and some with u > 0 (same for v(·, λ), λ ∈ Λ); reason: the same instances: for bounded functions the inf/sup sign conditions are the existence of such states; measurability is implicit in the paper
--   - generalization: agent i's type λ_i ~ F_i (joint law not specified) → any joint law Q on ℝⁿ under which each λ_i ∈ Λ almost surely; reason: independent types with marginals F_i are a special case
--   - reading: "we transform the problem into one where the principal faces a single agent whose type distribution is F_pivotal" → equality of the acceptance probabilities and of the objectives for every Θ₁, and F_pivotal is a type distribution on Λ; reason: the displayed constraint does not involve λ (and omits "if Θ₁ ≠ ∅"), so the reduction concerns the objective
--   - reading: "all the analysis in the baseline model carries over to this extension" → clause (i), F_pivotal gives an environment satisfying every standing assumption, so each baseline result about (P*) applies to it verbatim; with (iii) the multi-agent objective is that environment's J. Claims about the multi-agent game itself are not stated; reason: the multi-agent game, its equilibrium and which results carry over are never pinned down (recorded in the inventory's source_scope); the pinned content is that the reduced problem is a baseline (P*) instance
--   - encoding: I = {1, 2, …, n} → Fin n with n ≥ 1; reason: the minimum needs a nonempty set of agents
-- source:
--   Li and Xu, Learning and Communication Towards Unanimous Consent, arXiv:2405.18521v3, Section 6.2, pp. 23-24 (PDF 24-25)

import Mathlib
import Definitions.hex_e2.hex_58.Def_UnanimousConsent_Model
import Definitions.hex_75.hex_27.Def_UnanimousConsent_PStar
import Definitions.hex_a3.hex_75.Def_UnanimousConsent_MultiAgent

open MeasureTheory Set

namespace UnanimousConsent

/-- **Section 6.2 pivotal-agent reduction** (arXiv:2405.18521v3, p. 24). With `n ≥ 1` agents
whose types have the joint law `Q` (each type in `Λ` almost surely), every agent accepts a
proposal iff the pivotal agent, the one with the lowest type `min_i λ_i`, does. Hence the law
`F_pivotal` of `min_i λ_i` is a type distribution on `Λ`, the probability that all agents accept
equals the probability that a single agent of type distribution `F_pivotal` accepts, and the
multi-agent objective equals the objective `J` of Problem (P*) with `F` replaced by
`F_pivotal`. -/
theorem section_6_2_pivotal (E : Env) (hE : E.Standing) (n : ℕ) (hn : 1 ≤ n)
    (Q : Measure (Fin n → ℝ)) [IsProbabilityMeasure Q] (hQ : ∀ i, Q {l | l i ∉ E.Λ} = 0) :
    ({ E with F := pivotalLaw Q } : Env).Standing ∧
      ∀ Θ₁ : Set ℝ, MeasurableSet Θ₁ → Θ₁ ⊆ stateSpace →
        Q.real (allAccept E Θ₁) =
            (pivotalLaw Q).real {l | l ∈ E.Λ ∧ 0 ≤ ∫ θ in Θ₁, E.v θ l ∂E.G} ∧
          multiObj E Q Θ₁ = ({ E with F := pivotalLaw Q } : Env).J Θ₁ := by sorry

end UnanimousConsent
