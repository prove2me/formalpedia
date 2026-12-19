-- Prove2me | Theorems.hex_c5.hex_ef.Thm_ReputationExit_proposition_3_commitment_value_bound
-- name    : ReputationExit.proposition_3_commitment_value_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:55:41.800745+00:00
-- url     : https://prove2.me/theorems/c5ef1f44-063d-5aa8-a2e1-21e94ffb2f3b
-- title:
--   Proposition 3 construction: survival $1-\xi$ gives $V_* \ge \min v\,(1-\xi)/\xi$
-- statement:
--   This is the payoff computation in the sketch of the construction for **Proposition 3** (Anti-Commitment) of Luo, *Reputation in the Shadow of Exit* (Section 3.2, p. 13): "for every $a^*\in N(c^*)$, set $f(a^*)=1-\xi$. This guarantees that
--   $$V_*\ge\min_{a^*\in N(c^*)}\frac{v(a^*,c^*)(1-\xi)}{\xi},$$
--   which grows larger than $M$ as $\xi$ grows small."
--
--   Work in the reduced environment, where each short-run response $r$ to the long-run action $c$ has survival probability $f(r,c)$ and expected flow payoff $\mathrm{pay}(r,c)=\mathbb E[f\,v]$. Without discounting ($\delta=1$), repeating $(r,c)$ forever is worth
--   $$\mathrm{rv}(r,c)=\sum_{t\ge0}f(r,c)^{t+1}v(r,c)=\frac{\mathrm{pay}(r,c)}{1-f(r,c)}.$$
--   Fix a commitment action $c^*$, $\xi>0$ and $m\in\mathbb R$. Assume:
--
--   - the set $N(c^*)$ of short-run best responses to $c^*$ is nonempty;
--   - every $r\in N(c^*)$ has survival probability $f(r,c^*)=1-\xi$;
--   - every $r\in N(c^*)$ has stage payoff at least $m$, in the sense that $\mathrm{pay}(r,c^*)\ge(1-\xi)m$.
--
--   Then:
--
--   1. for every $r\in N(c^*)$, $\mathrm{rv}(r,c^*)=\mathrm{pay}(r,c^*)/\xi$;
--   2. the worst-case value of committing to $c^*$ satisfies
--   $$\min_{r\in N(c^*)}\mathrm{rv}(r,c^*)\ \ge\ \frac{m(1-\xi)}{\xi};$$
--   3. if the lower Stackelberg payoff $V_*=\sup_c\min_{r\in N(c)}\mathrm{rv}(r,c)$ is finite, then $V_*\ge m(1-\xi)/\xi$.
--
--   With $m=\min_{a^*}v(a^*,c^*)$ this is the source's bound. Choosing $\xi$ small makes $V_*$ exceed any prescribed $M$, which is the role of the bound in Proposition 3.
--
--   **Formalization Note.** $V_*$ is a supremum in $\mathbb R$. Lean's `sSup` of an unbounded set is $0$, so part 3 assumes that the lower Stackelberg values are bounded above.
-- source:
--   Luo, Reputation in the Shadow of Exit, arXiv:2404.18884v8, Section 3.2, construction sketch after Proposition 3, p. 13

import Definitions.hex_79.hex_27.Def_ReputationExit_Model
set_option autoImplicit false

namespace ReputationExit

/-- Luo, arXiv:2404.18884v8, Section 3.2, p. 13 (construction for Proposition 3): "for every a* ∈ N(c*), set f(a*) = 1-ξ. This guarantees that V_* ≥ min_{a*∈N(c*)} v(a*,c*)(1-ξ)/ξ". -/
theorem proposition_3_commitment_value_bound {R Y : Type*} (E : Env R Y) (cstar : E.C) (ξ m : ℝ)
    (hξ : 0 < ξ) (hne : (E.resp (PMF.pure cstar)).Nonempty)
    (hsurv : ∀ r ∈ E.resp (PMF.pure cstar), E.surv r cstar = 1 - ξ)
    (hpay : ∀ r ∈ E.resp (PMF.pure cstar), (1 - ξ) * m ≤ E.pay r cstar) :
    (∀ r ∈ E.resp (PMF.pure cstar), E.repeatedValue 1 r cstar = E.pay r cstar / ξ) ∧
    m * (1 - ξ) / ξ ≤ E.lowerResp 1 cstar ∧
    (BddAbove (Set.range (E.lowerResp 1)) → m * (1 - ξ) / ξ ≤ E.lowerStackelberg 1) := by sorry

end ReputationExit
