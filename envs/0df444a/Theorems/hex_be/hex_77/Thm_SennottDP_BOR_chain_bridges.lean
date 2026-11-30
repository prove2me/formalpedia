-- Prove2me | Theorems.hex_be.hex_77.Thm_SennottDP_BOR_chain_bridges
-- name    : SennottDP.BOR.chain_bridges
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T08:40:37.557103+00:00
-- url     : https://prove2.me/theorems/be773537-bba1-491c-bced-873e025e01f9
-- title:
--   History sums of a stationary policy as taboo matrix powers
-- statement:
--   Let $d$ be a randomized stationary policy and consider the Markov chain it induces, with transition matrix $P(d)$, $P_{kj}(d)=\sum_a d(a\mid k)P_{kj}(a)$. For a set $G$ let ${}_GP^{(t)}_{ij}$ be the taboo probability of moving from $i$ to $j$ in $t$ steps while avoiding $G$ at times $1,\dots,t$, and $C(k,d)=\sum_a d(a\mid k)C(k,a)$. Then for all states $i,j$, sets $G$ and times $t$:
--
--   1. $P_d(X_t=j\mid X_0=i)=P^{(t)}_{ij}(d)$;
--   2. $P_d(T=t,\,X_t=j\mid X_0=i)=\mathrm{fh}(d,G,i,t,j)$, i.e. for $t\ge 1$ and $j\in G$ it equals $\sum_k {}_GP^{(t-1)}_{ik}P_{kj}(d)$, and it is $0$ otherwise, where $T$ is the first passage time to $G$;
--   3. $E_d[C(X_t,A_t)\mid X_0=i]=\sum_j P^{(t)}_{ij}(d)\,C(j,d)$;
--   4. $$c_{iG}(d)=\sum_{t\ge0}\sum_j {}_GP^{(t)}_{ij}\,C(j,d).$$
--
--   Here the left-hand sides are the quantities defined through the history probabilities of the process under $d$ (a general policy that uses the distribution $d(\cdot\mid i_n)$ after every history). The result identifies them with the standard Markov chain expressions of Sennott (1999), Appendix C, which makes first passage and renewal arguments available for stationary policies.
-- source:
--   Sennott, Stochastic Dynamic Programming and the Control of Queueing Systems (Wiley, 1999), §2.3 (2.6), p. 23, and Appendix C.1, pp. 292-296 (n-step and taboo probabilities, first passages)

import Mathlib
import Definitions.hex_1c.hex_42.Def_SennottDP_BOR_ChainMatrix

open scoped ENNReal NNReal
open Filter Topology

namespace SennottDP.BOR

/-- The history sums of a randomized stationary policy `d` are matrix quantities of the induced
chain: state probabilities are powers of `P(d)`, first passage hits and costs are taboo powers. -/
theorem chain_bridges {S Act : Type} [Countable S] (M : SennottDP.Discounted.MDC S Act)
    (d : RandStationaryPolicy M) :
    (∀ i t j, stateProb d.toPolicy i t j = pw (kerG d ∅) t i j) ∧
    (∀ i G t j, firstPassHit d.toPolicy i G t j = fh d G i t j) ∧
    (∀ i t, expCost d.toPolicy i t = ∑' j, pw (kerG d ∅) t i j * cst d j) ∧
    (∀ i G, passageCost d.toPolicy i G = ∑' t, ∑' j, pw (kerG d G) t i j * cst d j) := by sorry

end SennottDP.BOR
