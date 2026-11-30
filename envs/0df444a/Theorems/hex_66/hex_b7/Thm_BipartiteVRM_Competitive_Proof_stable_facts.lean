-- Prove2me | Theorems.hex_66.hex_b7.Thm_BipartiteVRM_Competitive_Proof_stable_facts
-- name    : BipartiteVRM.Competitive.Proof.stable_facts
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T05:06:57.327809+00:00
-- url     : https://prove2.me/theorems/66b782df-eed9-4d11-a4a3-a0c0dba6f40f
-- title:
--   Structure of the VRM state at any time t
-- statement:
--   Fix $\gamma>1$, a tie rule, an input, and a time $t\ge0$, and let $b=$ `stateAt t` be the last engine state with clock at most $t$, with offline matching $M_t$. Then:
--
--   1. every item with $a_v\le t$ is inserted in $b$, and every inserted item has arrived by time $t$;
--   2. $M_t$ is a matching between requests and servers whose edges join inserted items;
--   3. (no readiness, Lemma 3.3) for every free request $r$ at time $t$ and every $M_t$-augmenting path $P$ from $r$ to a free server in the graph of inserted items,
--   $$\gamma\,(t-a_r)<\varphi_{M_t}(P)=\gamma D(P\setminus M_t)-D(P\cap M_t);$$
--   4. every request whose final output pair has arrival $a_r\le t$ and match time $>t$ is free at time $t$.
--
--   These facts connect the event engine with the time-indexed charging argument of §4.
-- source:
--   Tung-Wei Kuo, A Deterministic O(log m)-Competitive Algorithm for Online Minimum Cost Bipartite Matching with Delays, STOC 2027 submission #528, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/528.pdf, §3.4 (pp. 8–9), Definition 3.2 and Lemma 3.3; §4.2 (p. 10)

import Definitions.hex_9e.hex_c2.Def_BipartiteVRM_Competitive_Specifications

set_option autoImplicit false

open Classical MeasureTheory

namespace BipartiteVRM.Competitive.Proof

theorem stable_facts {X : Type*} [MetricSpace X] (I : Input X) (γ : ℝ) (hγ : 1 < γ)
    (tie : TieRule) (t : ℝ) (ht : 0 ≤ t) :
    (∀ v ∈ I.items, I.arrival v ≤ t → v ∈ (stateAt I γ tie t).inserted) ∧
    (∀ v ∈ (stateAt I γ tie t).inserted, v ∈ I.items ∧ I.arrival v ≤ t) ∧
    IsMatching I.requests I.servers (stateAt I γ tie t).off ∧
    (∀ e ∈ (stateAt I γ tie t).off, Sum.inl e.1 ∈ (stateAt I γ tie t).inserted ∧
        Sum.inr e.2 ∈ (stateAt I γ tie t).inserted) ∧
    (∀ r ∈ freeAt I γ tie t, ∀ P : List Vertex,
        Augmenting (stateAt I γ tie t).inserted (stateAt I γ tie t).off r P →
        γ * (t - I.arrival (.inl r)) <
          netCost (edgeDistance I) γ (stateAt I γ tie t).off P) ∧
    (∀ ev ∈ output I γ tie, I.arrival (.inl ev.request) ≤ t → t < ev.time →
        ev.request ∈ freeAt I γ tie t) := by sorry

end BipartiteVRM.Competitive.Proof
