-- Prove2me | Theorems.hex_9a.hex_e3.Thm_ChenCapacityTerminals_Exact_Cert_demand_feasibility_integral
-- name    : ChenCapacityTerminals.Exact.Cert.demand_feasibility_integral
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T05:27:02.538311+00:00
-- url     : https://prove2.me/theorems/9ae30290-c65c-506a-9a62-a5b3e8baced8
-- title:
--   Integral supply–demand: with integer capacities and demands the delivering flow can be chosen integral
-- statement:
--   This is the integral form of the max-flow test used in the paper. In the proof of Corollary 5.1: "After clearing the denominator, choose an integral maximum flow in the assignment network. Its assigned shares in scaled units are integers." Corollary 2.4 likewise notes that "this test uses one polynomial common denominator."
--
--   Let $G$ be a finite directed network with nonnegative capacities $c$ and at most one arc per ordered pair. Let $\mathrm{Src}$ be a set of sources and $w\ge0$ a demand at every vertex. Write $f(X)$ for the capacity of the arcs entering $X$. Suppose:
--   1. every set avoiding the sources satisfies $w(X)\le f(X)$;
--   2. all arc capacities and all demands are integers.
--
--   Then there is an **integral** flow $g$ with $0\le g\le c$ on the arcs whose net inflow at every vertex $v\notin\mathrm{Src}$ is exactly $w(v)$.
--
--   **Formalization Note.** Networks and flows are those of `FlowsNetworks.MaxFlow`. The net inflow is $-\mathrm{netFlowOut}$, $f(X)$ is `arcSum G G.cap Xᶜ X`, and integrality means that each value is the cast of an integer.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 5, proof of Corollary 5.1 ('After clearing the denominator, choose an integral maximum flow in the assignment network. Its assigned shares in scaled units are integers'); Section 2, Corollary 2.4 and its proof.

import Definitions.hex_93.hex_0f.Def_FlowsNetworks_MaxFlow_Network

open Finset FlowsNetworks.MaxFlow

namespace ChenCapacityTerminals.Exact.Cert

theorem demand_feasibility_integral {N : Type} [Fintype N] [DecidableEq N] (G : Network N) (Src : Finset N)
    (w : N → ℝ) (hw : ∀ v, 0 ≤ w v)
    (hcut : ∀ X : Finset N, Disjoint X Src → X.sum w ≤ arcSum G G.cap Xᶜ X)
    (hcapZ : ∀ p ∈ G.arcs, ∃ n : ℤ, G.cap p.1 p.2 = n) (hwZ : ∀ v, ∃ n : ℤ, w v = n) :
    ∃ g : N → N → ℝ, SupportedOnArcs G g ∧
      (∀ p ∈ G.arcs, 0 ≤ g p.1 p.2 ∧ g p.1 p.2 ≤ G.cap p.1 p.2) ∧
      (∀ v, v ∉ Src → -netFlowOut G g v = w v) ∧
      ∀ p ∈ G.arcs, ∃ n : ℤ, g p.1 p.2 = n := by sorry

end ChenCapacityTerminals.Exact.Cert
