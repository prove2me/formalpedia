-- Prove2me | Theorems.hex_9b.hex_63.Thm_BipartiteVRM_Competitive_Proof_waiting_bound
-- name    : BipartiteVRM.Competitive.Proof.waiting_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T05:07:07.456271+00:00
-- url     : https://prove2.me/theorems/9b630c6f-e1ef-579a-89a2-21bffc5822f4
-- title:
--   Total request waiting time is O(log m) OPT
-- statement:
--   For every $\gamma>1$, every tie rule, and every input with $m\ge1$ pairs, the total waiting time of requests under VRM satisfies
--
--   $$W_R=\sum_{r\in R}(t_r-a_r)\le\bigl[1+(\gamma+1)(1+\ln m)\bigr]\mathrm{OPT}.$$
--
--   Combined with Lemma 4.1 this yields Theorem 1.1.
-- source:
--   Tung-Wei Kuo, A Deterministic O(log m)-Competitive Algorithm for Online Minimum Cost Bipartite Matching with Delays, STOC 2027 submission #528, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/528.pdf, §4.5 (p. 12), first display

import Definitions.hex_9e.hex_c2.Def_BipartiteVRM_Competitive_Specifications

set_option autoImplicit false

open Classical MeasureTheory

namespace BipartiteVRM.Competitive.Proof

theorem waiting_bound {X : Type*} [MetricSpace X] (I : Input X) (γ : ℝ) (hγ : 1 < γ)
    (tie : TieRule) (hm : 0 < I.size) :
    requestWaiting I γ tie ≤ (1 + (γ + 1) * (1 + Real.log (I.size : ℝ))) * OPT I := by sorry

end BipartiteVRM.Competitive.Proof
