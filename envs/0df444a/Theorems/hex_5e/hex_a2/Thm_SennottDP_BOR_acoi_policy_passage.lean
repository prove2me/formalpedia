-- Prove2me | Theorems.hex_5e.hex_a2.Thm_SennottDP_BOR_acoi_policy_passage
-- name    : SennottDP.BOR.acoi_policy_passage
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T08:38:53.557255+00:00
-- url     : https://prove2.me/theorems/5ea262b4-2df9-5cd3-a969-2c2c5f3bc48c
-- title:
--   ACOI policies reach $D(e)\cap R(e)$ in finite expected time and cost
-- statement:
--   Let $h$ be a real function with $h\ge -L$ for a constant $L\ge0$, let $J\ge0$ and $\varepsilon>0$, and let $e$ be a stationary policy satisfying the average cost optimality inequality at every state,
--   $$J+h(i)\ \ge\ C(i,e)+\sum_j P_{ij}(e)h(j),\qquad i\in S.$$
--   Assume that $D(e)=\{i: C(i,e)\le J+\varepsilon\}$ is finite and that every recurrent state of the chain induced by $e$ is positive recurrent. Let $R(e)$ be the set of positive recurrent states. Then
--
--   1. $e\in\Re^*(i, D(e)\cap R(e))$ for every state $i$: the set $D(e)\cap R(e)$ is reached in finite expected time and with finite expected cost;
--   2. if any two positive recurrent states communicate, then $e$ is $x$ standard for every $x\in R(e)$.
--
--   This is part (iii) of Theorem 7.5.6 of Sennott (1999), p. 145, stated with the properties of $e$ that its proof uses: under (BOR), a policy realizing the minimum in the ACOI for a limit function satisfies the hypotheses by Theorem 7.2.3 and part (ii).
-- source:
--   Sennott, Stochastic Dynamic Programming and the Control of Queueing Systems (Wiley, 1999), Theorem 7.5.6(iii), p. 145

import Mathlib
import Definitions.hex_56.hex_9f.Def_SennottDP_BOR_Assumptions

open scoped ENNReal NNReal
open Filter Topology

namespace SennottDP.BOR

/-- Sennott (1999), Theorem 7.5.6(iii), p. 145, isolated: let `h ≥ -L` and let the stationary
policy `e` satisfy the ACOI `J + h(i) ≥ C(i,e) + ∑_j P_{ij}(e) h(j)` at every state. If the set
`D(e) = {i | C(i,e) ≤ J + ε}` (`ε > 0`) is finite and every recurrent state of `e` is positive
recurrent, then `e ∈ ℜ*(i, D(e) ∩ R(e))` for every `i`, `R(e)` the set of positive recurrent
states; and if `R(e)` is a single communicating class, then `e` is `x` standard for every
`x ∈ R(e)`. -/
theorem acoi_policy_passage {S Act : Type} [Countable S] (M : SennottDP.Discounted.MDC S Act)
    (h : S → ℝ) (L J ε : ℝ) (hL : 0 ≤ L) (hhL : ∀ j, -L ≤ h j) (hJ0 : 0 ≤ J) (hε : 0 < ε)
    (e : StationaryPolicy M)
    (hacoi : ∀ k, (M.C k (e.1 k) : EReal) + nextExp M h k (e.1 k) ≤ ((J + h k : ℝ) : EReal))
    (hfin : (lowCostSetOf M e (ENNReal.ofReal J + ENNReal.ofReal ε)).Finite)
    (hrec : ∀ j, Recurrent e.toPolicy j → PosRecurrent e.toPolicy j) :
    (∀ i, InRStar e.toPolicy i
      (lowCostSetOf M e (ENNReal.ofReal J + ENNReal.ofReal ε) ∩ {j | PosRecurrent e.toPolicy j})) ∧
    ((∀ x y, PosRecurrent e.toPolicy x → PosRecurrent e.toPolicy y →
          Communicate e.toPolicy x y) →
        ∀ x, PosRecurrent e.toPolicy x → IsZStandard e.toPolicy x) := by sorry

end SennottDP.BOR
