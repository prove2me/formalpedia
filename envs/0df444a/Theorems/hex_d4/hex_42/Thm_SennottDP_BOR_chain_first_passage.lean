-- Prove2me | Theorems.hex_d4.hex_42.Thm_SennottDP_BOR_chain_first_passage
-- name    : SennottDP.BOR.chain_first_passage
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T08:40:36.263102+00:00
-- url     : https://prove2.me/theorems/d442e83b-b62e-4291-ab4a-5e5bc589fb91
-- title:
--   Mean first passage time as a sum of survival probabilities
-- statement:
--   Let $d$ be a randomized stationary policy, $G$ a set of states, $i$ a state and $T=\min\{n\ge1: X_n\in G\}$ the first passage time to $G$ for the chain induced by $d$ started at $i$. Then
--
--   1. $$P_d(T<\infty\mid X_0=i)=\sum_{t\ge0}P_d(T=t\mid X_0=i);$$
--   2. if $\sum_{t\ge0}P_d(T>t\mid X_0=i)<\infty$, then $d\in\Re(i,G)$, i.e. $G$ is entered with probability one and $m_{iG}(d)<\infty$;
--   3. if $d\in\Re(i,G)$, then $$m_{iG}(d)=\sum_{t\ge0}P_d(T>t\mid X_0=i).$$
--
--   This is the tail-sum formula for the mean of a nonnegative integer random variable (Sennott 1999, Appendix C.1, p. 295, where $m_{iG}$ is defined as $\infty$ when $G$ is missed with positive probability), stated for the matrix expressions of `Def_SennottDP_BOR_ChainMatrix`.
-- source:
--   Sennott, Stochastic Dynamic Programming and the Control of Queueing Systems (Wiley, 1999), Appendix C.1, p. 295 (first passage time T, mean m_iG)

import Mathlib
import Definitions.hex_1c.hex_42.Def_SennottDP_BOR_ChainMatrix

open scoped ENNReal NNReal
open Filter Topology

namespace SennottDP.BOR

/-- First passage law of the chain induced by a randomized stationary policy `d`:
`P(T < ∞) = ∑_t P(T = t)`; if `∑_t P(T > t) < ∞` then `d ∈ ℜ(i,G)`; and for `d ∈ ℜ(i,G)`,
`m_{iG}(d) = ∑_{t ≥ 0} P(T > t)`. -/
theorem chain_first_passage {S Act : Type} [Countable S] (M : SennottDP.Discounted.MDC S Act)
    (d : RandStationaryPolicy M) :
    (∀ i G, hitProb d.toPolicy i G = ∑' t, fp d G i t) ∧
    (∀ i G, ∑' t, sv d G i t ≠ ⊤ → InR d.toPolicy i G) ∧
    (∀ i G, InR d.toPolicy i G → meanPassage d.toPolicy i G = ∑' t, sv d G i t) := by sorry

end SennottDP.BOR
