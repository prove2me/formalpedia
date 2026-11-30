-- Prove2me | Theorems.hex_4e.hex_f6.Thm_ChenCapacityTerminals_Exact_Cert_demand_feasibility
-- name    : ChenCapacityTerminals.Exact.Cert.demand_feasibility
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T04:53:55.411484+00:00
-- url     : https://prove2.me/theorems/4ef62d12-a95b-5424-9064-d8725fb83751
-- title:
--   Supply–demand by max-flow/min-cut: if $w(X)\le f(X)$ for all source-free $X$, the sources deliver $w$
-- statement:
--   This is the max-flow/min-cut step used in the proof of Corollary 2.4: "Identify these sources. Give each remaining vertex an arc to a new sink of capacity $Lb(v)/(C_dt)$. Failure to saturate all these arcs is equivalent by max-flow/min-cut to a set $X$ disjoint from the sources with $f(X)<Lb(X)/(C_dt)$." It is stated here for arbitrary nonnegative demands, a supply–demand theorem of Gale type. The same flow test is used again in Section 5.
--
--   Let $G$ be a finite directed network with nonnegative capacities $c$ and at most one arc per ordered pair. Let $\mathrm{Src}$ be a set of source vertices, and let $w\ge0$ assign a demand to every vertex. Write $f(X)$ for the capacity of the arcs entering $X$. Suppose every set avoiding the sources can be supplied through its entering arcs:
--   $$w(X)\le f(X)\qquad\text{for every }X\text{ disjoint from }\mathrm{Src}.$$
--   Then there is a flow $g$ with $0\le g\le c$ on the arcs whose net inflow at every vertex $v\notin\mathrm{Src}$ is exactly $w(v)$. In other words, the sources jointly deliver the demands. The net balance at the sources is unconstrained.
--
--   **Formalization Note.** Networks and flows are those of `FlowsNetworks.MaxFlow`. The net inflow is $-\mathrm{netFlowOut}$, and $f(X)$ is `arcSum G G.cap Xᶜ X`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 2, proof of Corollary 2.4 ('Failure to saturate all these arcs is equivalent by max-flow/min-cut to a set X disjoint from the sources with f(X) < Lb(X)/(C_d t)'), stated for general demands; also used in Section 5.

import Definitions.hex_93.hex_0f.Def_FlowsNetworks_MaxFlow_Network

open Finset FlowsNetworks.MaxFlow

namespace ChenCapacityTerminals.Exact.Cert

theorem demand_feasibility {N : Type} [Fintype N] [DecidableEq N] (G : Network N) (Src : Finset N)
    (w : N → ℝ) (hw : ∀ v, 0 ≤ w v)
    (hcut : ∀ X : Finset N, Disjoint X Src → X.sum w ≤ arcSum G G.cap Xᶜ X) :
    ∃ g : N → N → ℝ, SupportedOnArcs G g ∧
      (∀ p ∈ G.arcs, 0 ≤ g p.1 p.2 ∧ g p.1 p.2 ≤ G.cap p.1 p.2) ∧
      ∀ v, v ∉ Src → -netFlowOut G g v = w v := by sorry

end ChenCapacityTerminals.Exact.Cert
