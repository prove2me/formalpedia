-- Prove2me | Theorems.hex_93.hex_5f.Thm_ChenCapacityTerminals_Exact_Oracle_capacity_scaling
-- name    : ChenCapacityTerminals.Exact.Oracle.capacity_scaling
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T12:26:10.641889+00:00
-- url     : https://prove2.me/theorems/935fa5d8-eee1-5422-ba11-5c79bbe80214
-- title:
--   Scaling all capacities by $c>0$ scales cuts and preserves minimum cuts and flow-cut answers
-- statement:
--   This is the denominator-clearing step used twice in the source. In Section 4: "The thresholds $U$ and original capacities are integral. To test conditioning, clear the single polynomially bounded denominator of $\eta_d$." In the proof of Corollary 5.1: "After clearing the denominator, choose an integral maximum flow in the assignment network."
--
--   Let $G$ be a directed multigraph on $V$ with arc records $e_i=(\mathrm{tl}_i,\mathrm{hd}_i,c_i)$, let $c>0$, and let $G_c$ be the network on the same vertex set with the same arc records in the same order and capacities $c\cdot c_i$. Then:
--   1. every cut scales: $f_{G_c}(X)=c\,f_G(X)$ for all $X$;
--   2. $G_c$ is valid if and only if $G$ is;
--   3. for all $s,t$, the minimum $s$-$t$ sink sides of $G_c$ and of $G$ coincide;
--   4. if $(x,X)$ is a flow-cut answer for the query $(G,s,t)$, then $(c\,x,X)$ is a flow-cut answer for $(G_c,s,t)$.
--
--   So an exact answer for the scaled network, for instance one with integral capacities after clearing a common denominator, is an exact answer for the original query.
--
--   **Formalization Note.** Flow-cut answers are the mission predicate `FlowCutAnswer`, minimum sides are `OptimalPair`, and $f$ is the mission's `cut`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4: 'To test conditioning, clear the single polynomially bounded denominator of eta_d'; and proof of Corollary 5.1: 'After clearing the denominator, choose an integral maximum flow in the assignment network.'

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Oracle

theorem capacity_scaling (G : Network) (c : ℝ) (hc : 0 < c) (s t : ℕ) :
    -- multiply every capacity by c > 0 (e.g. to clear a common denominator)
    let Gc : Network := ⟨G.vertices, G.arcs.map fun e => ⟨e.tail, e.head, c * e.capacity⟩⟩
    -- cuts scale by c ...
    (∀ X : Finset ℕ, cut Gc X = c * cut G X) ∧
    -- ... so validity and minimum s-t sink sides are unchanged ...
    (Gc.Valid ↔ G.Valid) ∧
    (∀ X : Finset ℕ, OptimalPair Gc s t X ↔ OptimalPair G s t X) ∧
    -- ... and a flow-cut answer for G scales to one for Gc with the same shore
    (∀ (flow : ℕ → ℝ) (X : Finset ℕ), FlowCutAnswer G s t flow X →
      FlowCutAnswer Gc s t (fun i => c * flow i) X) := by sorry

end ChenCapacityTerminals.Exact.Oracle
