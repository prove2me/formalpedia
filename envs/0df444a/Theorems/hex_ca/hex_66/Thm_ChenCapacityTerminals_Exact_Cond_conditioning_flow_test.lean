-- Prove2me | Theorems.hex_ca.hex_66.Thm_ChenCapacityTerminals_Exact_Cond_conditioning_flow_test
-- name    : ChenCapacityTerminals.Exact.Cond.conditioning_flow_test
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T07:15:58.032724+00:00
-- url     : https://prove2.me/theorems/ca66da95-076b-5315-90c9-d6f40a472e27
-- title:
--   Conditioning test: $f_D(X)\ge\eta\,b(X)$ for all nonroot sets iff one root flow delivers $\eta\,b(v)$ everywhere
-- statement:
--   This is the conditioning test after Corollary 4.1: "The property in Corollary 4.1 can be tested without knowing $\lambda$. Attach a supersink and add an arc of capacity $\eta_d b(v)$ from each nonroot $v$ to it. A single flow from the contracted root saturates all these arcs if and only if (3) holds for every remaining set."
--
--   Let $D$ be a finite directed network with root $q$, nonnegative capacities, and at most one arc per ordered pair. Let $b(v)\ge0$ be masses and $\eta\ge0$ a rate. For a set $X$ of vertices write $f_D(X)$ for the capacity of the arcs entering $X$ and $b(X)=\sum_{v\in X}b(v)$. The following are equivalent.
--   1. **Conditioning (3).** For every set $X$ of nonroots,
--   $$f_D(X)\ \ge\ \eta\, b(X) .$$
--   2. **One saturating flow.** There is a flow $g$ with $0\le g\le c$ on the arcs whose net inflow at every nonroot $v$ is exactly $\eta\,b(v)$. Equivalently, after routing it on to the supersink, every added arc $v\to z$ is saturated.
--
--   This lets the schedule check the conditioning hypothesis of Theorem 3.2 with a single flow before each batch, even when the scale guess is wrong.
--
--   **Formalization Note.** Networks and flows are those of `FlowsNetworks.MaxFlow`. The net inflow is $-\mathrm{netFlowOut}$ and $f_D(X)$ is `arcSum G G.cap Xᶜ X`. The supersink arcs are represented by the prescribed net inflows.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4, paragraph after Corollary 4.1: 'Attach a supersink and add an arc of capacity eta_d b(v) from each nonroot v to it. A single flow from the contracted root saturates all these arcs if and only if (3) holds for every remaining set.'

import Definitions.hex_93.hex_0f.Def_FlowsNetworks_MaxFlow_Network

open Finset FlowsNetworks.MaxFlow

namespace ChenCapacityTerminals.Exact.Cond

theorem conditioning_flow_test {N : Type} [Fintype N] [DecidableEq N] (G : Network N) (q : N)
    (b : N → ℝ) (hb : ∀ v, 0 ≤ b v) (η : ℝ) (hη : 0 ≤ η) :
    -- the network is conditioned at rate η: (3) holds for every set of nonroots ...
    (∀ X : Finset N, q ∉ X → η * X.sum b ≤ arcSum G G.cap Xᶜ X) ↔
    -- ... iff one flow from the root delivers η b(v) to every nonroot v
    ∃ g : N → N → ℝ, SupportedOnArcs G g ∧
      (∀ p ∈ G.arcs, 0 ≤ g p.1 p.2 ∧ g p.1 p.2 ≤ G.cap p.1 p.2) ∧
      ∀ v, v ≠ q → -netFlowOut G g v = η * b v := by sorry

end ChenCapacityTerminals.Exact.Cond
