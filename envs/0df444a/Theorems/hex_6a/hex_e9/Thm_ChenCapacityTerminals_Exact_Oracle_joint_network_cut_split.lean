-- Prove2me | Theorems.hex_6a.hex_e9.Thm_ChenCapacityTerminals_Exact_Oracle_joint_network_cut_split
-- name    : ChenCapacityTerminals.Exact.Oracle.joint_network_cut_split
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T10:39:57.019194+00:00
-- url     : https://prove2.me/theorems/6ae928ec-2f4e-5e2c-96ec-2ace05058ca0
-- title:
--   Section 4.1 packing: joint cuts split as sums and minimum joint cuts project to component minima
-- statement:
--   This is the packing construction of Section 4.1 of the source on the mission's networks: "Give its networks disjoint copies of all vertices and arcs, then identify only their sources with one another and their sinks with one another. A feasible joint cut is a tuple of component cuts and its value is their sum. Consequently every minimum-cut partition projects to an individual minimum cut in every component, including tied components."
--
--   Let $G_1$ and $G_2$ be valid directed networks on vertex sets $V_1$ and $V_2$ that share exactly a source $s$ and a sink $t$:
--   $$V_1\cap V_2=\{s,t\}.$$
--   Let $U$ be the joint network on $V_1\cup V_2$ whose arc list is the concatenation of the two arc lists. Then:
--   1. for every vertex set $X$,
--   $$
--   f_U(X)=f_{G_1}(X\cap V_1)+f_{G_2}(X\cap V_2);
--   $$
--   2. if $X$ is a minimum $s$-$t$ sink side of $U$, then $X\cap V_i$ is a minimum $s$-$t$ sink side of $G_i$ for each $i=1,2$.
--
--   Applied repeatedly, this lets one packed maximum-flow call answer every query of a block, as long as the oracle returns a minimum-cut partition and not only a scalar value.
--
--   **Formalization Note.** Sink sides and optimality are the mission predicates `PairSide` and `OptimalPair`, and $f$ is `cut`.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4.1 'Counting full-size oracle calls', second paragraph: 'Give its networks disjoint copies of all vertices and arcs, then identify only their sources ... A feasible joint cut is a tuple of component cuts and its value is their sum. Consequently every minimum-cut partition projects to an individual minimum cut in every component'.

import Definitions.hex_ba.hex_c3.Def_ChenCapacityTerminals_Exact_Specifications

set_option autoImplicit false

open ChenCapacityTerminals.Exact

open Finset

namespace ChenCapacityTerminals.Exact.Oracle

theorem joint_network_cut_split (G1 G2 : Network) (hV1 : G1.Valid) (hV2 : G2.Valid) (s t : ℕ)
    (hI : G1.vertices ∩ G2.vertices = {s, t}) :
    -- the joint network: disjoint copies sharing only the source s and the sink t
    let U : Network := ⟨G1.vertices ∪ G2.vertices, G1.arcs ++ G2.arcs⟩
    -- a joint cut is the tuple of its component cuts, and its value is their sum ...
    (∀ X : Finset ℕ, cut U X = cut G1 (X ∩ G1.vertices) + cut G2 (X ∩ G2.vertices)) ∧
    -- ... so every minimum joint s-t cut projects to a minimum s-t cut in every component
    (∀ X : Finset ℕ, OptimalPair U s t X →
      OptimalPair G1 s t (X ∩ G1.vertices) ∧ OptimalPair G2 s t (X ∩ G2.vertices)) := by sorry

end ChenCapacityTerminals.Exact.Oracle
