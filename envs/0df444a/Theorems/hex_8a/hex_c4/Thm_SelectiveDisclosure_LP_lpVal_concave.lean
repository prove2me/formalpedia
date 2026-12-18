-- Prove2me | Theorems.hex_8a.hex_c4.Thm_SelectiveDisclosure_LP_lpVal_concave
-- name    : SelectiveDisclosure.LP.lpVal_concave
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T10:28:14.805793+00:00
-- url     : https://prove2.me/theorems/8ac47d6a-d44a-5698-aa1e-923facb27724
-- title:
--   Concavity of the recommendation value $V_v$
-- statement:
--   **Concavity of the recommendation program's value.**
--
--   Let $(\Theta, A, \pi_0, u^s, u^r)$ be an environment with finite $\Theta$ and $A$, let $v \in \mathbb R$ be an outside value, and let $V_v(b)$ be the value of the obedient recommendation program at the belief $b$: the supremum of $\sum_\theta \sum_o J(\theta,o)\,\mathrm{val}(o)$ over nonnegative obedient joints $J$ of states and recommendations ($o \in A$ or "conceal") with state marginal $b$, where $\mathrm{val}(a) = u^s(a)$ and $\mathrm{val}(\text{conceal}) = v$. Then $V_v$ is concave on the probability simplex $\Delta(\Theta)$: for beliefs $b_1, b_2 \in \Delta(\Theta)$ and $c, d \ge 0$ with $c + d = 1$,
--
--   $$
--   c\,V_v(b_1) + d\,V_v(b_2) \le V_v(c\,b_1 + d\,b_2).
--   $$
--
--   Concavity lets Jensen's inequality bound the payoff of a sender who experiments adaptively before using a recommendation experiment: in expectation over posteriors, the value of the program cannot exceed its value at the current belief. This is the bound used for the type-$N$ sender in the bounded-support case of the constructive proof of footnote 10.
-- source:
--   Auxiliary to the constructive proof of footnote 10 (p. 10, PDF 11) of Dai, Fudenberg and Pei, Bayesian Persuasion with Selective Disclosure, arXiv:2601.05914v1 (bounded-support case); concavity of persuasion values as in Kamenica and Gentzkow (2011).

import Mathlib
import Definitions.hex_19.hex_f3.Def_SelectiveDisclosure_recLP

namespace SelectiveDisclosure

theorem LP.lpVal_concave {Θ A : Type*} [Fintype Θ] [Fintype A] (E : Environment Θ A) (v : ℝ) :
    ConcaveOn ℝ (stdSimplex ℝ Θ) (LP.lpVal E v) := by sorry

end SelectiveDisclosure
