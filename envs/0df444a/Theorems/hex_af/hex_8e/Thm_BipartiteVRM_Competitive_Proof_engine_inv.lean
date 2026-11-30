-- Prove2me | Theorems.hex_af.hex_8e.Thm_BipartiteVRM_Competitive_Proof_engine_inv
-- name    : BipartiteVRM.Competitive.Proof.engine_inv
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T05:06:52.227177+00:00
-- url     : https://prove2.me/theorems/af8edbdf-d9f9-4891-ade8-cc1428536b01
-- title:
--   Reachable VRM states are valid, caches hold minimum augmenting paths, and the clock and output only grow
-- statement:
--   Fix $\gamma>1$, a causal tie rule, and an input $I$ in a metric space. Let $b_n$ be the $n$-th state of the VRM event engine. Then:
--
--   1. $b_n$ is a valid state: the inserted items have been revealed, the offline matching $M^{\mathrm{OFF}}$ and the online output are matchings saturating exactly the same items, the output has no repeated request or server, and every output pair is matched no earlier than both arrivals;
--   2. the path cache is valid: for each free inserted request $r$, the cached path is absent exactly when no $M^{\mathrm{OFF}}$-augmenting path from $r$ exists in $H$, and otherwise it is a minimum $\gamma$-net-cost augmenting path;
--   3. every inserted item $v$ has $a_v\le$ the current clock, and the engine's recorded arrival times and distances agree with the true ones on inserted items;
--   4. the clock is nondecreasing and the output list of $b_n$ is a prefix of that of $b_{n+1}$.
--
--   This invariant is the backbone of the execution analysis: it justifies the statements in §3.3 that the minimum augmenting paths of other requests are unchanged by a request arrival and that output decisions are feasible and irrevocable.
-- source:
--   Tung-Wei Kuo, A Deterministic O(log m)-Competitive Algorithm for Online Minimum Cost Bipartite Matching with Delays, STOC 2027 submission #528, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/528.pdf, §3.3 (pp. 8), Event RA/SA/AU descriptions and the paragraph after them

import Definitions.hex_9e.hex_c2.Def_BipartiteVRM_Competitive_Specifications

set_option autoImplicit false

open Classical MeasureTheory

namespace BipartiteVRM.Competitive.Proof

theorem engine_inv {X : Type*} [MetricSpace X] (I : Input X) (γ : ℝ) (hγ : 1 < γ)
    (tie : TieRule) (n : ℕ) :
    StateValid I (state I γ tie n) ∧ CacheValid γ (state I γ tie n) ∧
    (∀ v ∈ (state I γ tie n).inserted, I.arrival v ≤ (state I γ tie n).clock ∧
        (state I γ tie n).arrival v = I.arrival v) ∧
    (∀ u ∈ (state I γ tie n).inserted, ∀ v ∈ (state I γ tie n).inserted,
        (state I γ tie n).distance u v = dist (I.location u) (I.location v)) ∧
    (state I γ tie n).clock ≤ (state I γ tie (n + 1)).clock ∧
    (state I γ tie n).output <+: (state I γ tie (n + 1)).output := by sorry

end BipartiteVRM.Competitive.Proof
