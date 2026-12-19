-- Prove2me | Theorems.hex_59.hex_70.Thm_SelectiveDisclosure_LP_lpVal_continuousOn
-- name    : SelectiveDisclosure.LP.lpVal_continuousOn
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T12:35:25.287142+00:00
-- url     : https://prove2.me/theorems/597085cc-79e2-5170-998b-4a4ffa8d3556
-- title:
--   Continuity of the recommendation-program value
-- statement:
--   Let $\Theta$ be the finite state space and $A$ the finite action set of the persuasion environment. For an outside value $v\in\mathbb R$ and a belief $b\in\Delta(\Theta)$, the *recommendation program* is
--
--   $$
--   \mathrm{LP}(v,b)\;=\;\max\Big\{\sum_{\theta}\sum_{a\in A}J(\theta,a)\,u^s(a)\;+\;v\sum_\theta J(\theta,\varnothing)\Big\},
--   $$
--
--   where the maximum is over nonnegative joint distributions $J$ on $\Theta\times(A\cup\{\varnothing\})$ with state marginal $b$, that is $\sum_o J(\theta,o)=b(\theta)$, that are **obedient**: whenever an action $a$ is recommended, the receiver weakly prefers $a$ to every other action, $\sum_\theta J(\theta,a)\,\big(u^r(\theta,a)-u^r(\theta,a')\big)\ge 0$. The recommendation $\varnothing$ means "conceal" and is worth the outside value $v$ to the sender.
--
--   **Claim.** The map $(v,b)\mapsto \mathrm{LP}(v,b)$ is continuous on $\mathbb R\times\Delta(\Theta)$.
--
--   Continuity in the belief is what makes the sender's continuation value upper semicontinuous across interim beliefs. Through Berge's maximum theorem, it also makes the set of optimal recommendation schemes a closed-graph correspondence, which is needed to select continuation equilibria uniformly in the interim belief.
-- source:
--   Auxiliary to arXiv:2601.05914v1, Theorem 3 (p. 13) and Appendix G; recommendation LP as in Kamenica–Gentzkow (2011)

import Mathlib
import Definitions.hex_19.hex_f3.Def_SelectiveDisclosure_recLP

namespace SelectiveDisclosure

/-- The value of the recommendation program is jointly continuous in the outside value `v` and the
state marginal `b ∈ Δ(Θ)`. -/
theorem LP.lpVal_continuousOn {Θ A : Type*} [Fintype Θ] [Fintype A] (E : Environment Θ A) :
    ContinuousOn (fun q : ℝ × (Θ → ℝ) => LP.lpVal E q.1 q.2) (Set.univ ×ˢ stdSimplex ℝ Θ) := by
  sorry

end SelectiveDisclosure
