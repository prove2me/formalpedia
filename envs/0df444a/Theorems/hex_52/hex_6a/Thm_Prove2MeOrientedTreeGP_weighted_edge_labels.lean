-- Prove2me | Theorems.hex_52.hex_6a.Thm_Prove2MeOrientedTreeGP_weighted_edge_labels
-- name    : Prove2MeOrientedTreeGP.weighted_edge_labels
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T05:44:51.703659+00:00
-- url     : https://prove2.me/theorems/526a41c8-ae0a-5124-87c2-c686920f2470
-- title:
--   Weighted selection with a path capacity equals the edge-label optimum
-- statement:
--   For an oriented finite tree, any k≥1 and real vertex weights, the supremum weight of a vertex set meeting each directed path in at most k vertices equals the supremum label weight. Labels 0≤a_v≤b_v≤k satisfy b_v−a_v≤1 and b_u≤a_v on each arc u→v. [Original source](https://arxiv.org/html/2604.15909#S5) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/general-position-oriented-trees/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/general-position-oriented-trees/AUDIT.md)
-- source:
--   Chandran–Di Stefano–Erskine–Haritha–Thomas–Tuite, Problem 5.2, oriented-tree clause, https://arxiv.org/html/2604.15909#S5

import Definitions.hex_17.hex_18.Def_Prove2MeOrientedTreeGP

open Prove2MeOrientedTreeGP

open scoped BigOperators

theorem Prove2MeOrientedTreeGP.weighted_edge_labels {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.IsTree)
    (E : V → V → Prop) (hE : Orientation G E) (k : ℕ) (hk : 1 ≤ k) (w : V → ℝ) :
    sSup {x | ∃ S : Finset V, PathCapacity E k S ∧ x=∑ v ∈ S, w v} =
    sSup {x | ∃ a b : V → ℕ, EdgeLabels E k a b ∧ x=∑ v, w v*((b v-a v : ℕ) : ℝ)} := by sorry
