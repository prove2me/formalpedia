-- Prove2me | Theorems.hex_84.hex_73.Thm_ChenCapacityTerminals_Exact_Oracle_residual_flow_cut_answer
-- name    : ChenCapacityTerminals.Exact.Oracle.residual_flow_cut_answer
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T11:06:32.933541+00:00
-- url     : https://prove2.me/theorems/847395dd-0dce-5ece-853f-49c7b331849d
-- title:
--   Arc-indexed maximum flow: residual reachability gives a flow-cut answer with a minimum $s$-$t$ cut
-- statement:
--   This is the oracle-output remark of Section 4.1 of the source, "A maximum-flow oracle returning a flow yields such a partition by residual reachability. A scalar value alone would not suffice," stated for the mission's arc-indexed flows. Parallel and antiparallel arc records are kept distinct.
--
--   Let $G$ be a valid directed multigraph on $V$ with arc records $e_0,\dots,e_{m-1}$ and capacities $c_i\ge0$, and let $s\ne t$ be vertices of $V$. Let $x=(x_i)$ be a flow indexed by arc positions:
--   1. $0\le x_i\le c_i$ for every $i$;
--   2. the divergence (outflow minus inflow) of $x$ vanishes at every vertex of $V\setminus\{s,t\}$.
--
--   Suppose $x$ is maximum, in the sense that its divergence at $s$ equals $f(X)$ for some $s$-$t$ sink side $X$. The residual graph has a step $u\to w$ when some arc $i$ either
--   - runs from $u$ to $w$ with $x_i<c_i$, or
--   - runs from $w$ to $u$ with $x_i>0$.
--
--   Let $Z$ be the set of vertices of $V$ not reachable from $s$ by residual steps. Then:
--   1. $(x,Z)$ is a valid flow-cut answer: $Z$ is an $s$-$t$ sink side and the divergence of $x$ at $s$ equals $f(Z)$;
--   2. $Z$ is a minimum $s$-$t$ sink side.
--
--   **Formalization Note.** The flow-cut answer is the mission predicate `FlowCutAnswer`, divergence is `divergence`, arc endpoints are read through `G.incidence`, and optimality is `OptimalPair`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4.1 'Counting full-size oracle calls', second paragraph: 'A maximum-flow oracle returning a flow yields such a partition by residual reachability. A scalar value alone would not suffice.'

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Oracle

theorem residual_flow_cut_answer (G : Network) (hV : G.Valid) (s t : ℕ) (hs : s ∈ G.vertices) (ht : t ∈ G.vertices)
    (hst : s ≠ t) (flow : ℕ → ℝ)
    (hb : ∀ i < G.arcs.length, 0 ≤ flow i ∧ flow i ≤ G.arcs[i]!.capacity)
    (hc : ∀ v ∈ G.vertices, v ≠ s → v ≠ t → divergence G flow v = 0)
    -- the flow is maximum: its value is attained by some s-t cut
    (hmax : ∃ X, PairSide G s t X ∧ divergence G flow s = cut G X) :
    -- the vertices not reachable from s along residual arcs form the sink side of a
    -- flow-cut answer, which is a minimum s-t cut
    ∃ Z : Finset ℕ,
      (∀ v, v ∈ Z ↔ v ∈ G.vertices ∧ ¬ Relation.ReflTransGen
        (fun u w => ∃ i : Fin G.arcs.length,
          (G.incidence.tail i = u ∧ G.incidence.head i = w ∧ flow i < (G.arcs.get i).capacity) ∨
          (G.incidence.tail i = w ∧ G.incidence.head i = u ∧ 0 < flow i)) s v) ∧
      FlowCutAnswer G s t flow Z ∧ OptimalPair G s t Z := by sorry

end ChenCapacityTerminals.Exact.Oracle
