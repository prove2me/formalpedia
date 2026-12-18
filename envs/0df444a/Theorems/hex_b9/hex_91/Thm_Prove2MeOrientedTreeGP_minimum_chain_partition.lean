-- Prove2me | Theorems.hex_b9.hex_91.Thm_Prove2MeOrientedTreeGP_minimum_chain_partition
-- name    : Prove2MeOrientedTreeGP.minimum_chain_partition
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-08T05:40:33.868626+00:00
-- url     : https://prove2.me/theorems/b991f72d-626f-5755-871f-f4a285d56eb3
-- title:
--   General position is a minimum cost reachability chain partition
-- statement:
--   For every orientation of a finite tree, gp is the minimum over reachability-chain partitions of the sum of min(2,|C|) over blocks C. [Original source](https://arxiv.org/html/2604.15909#S5) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/general-position-oriented-trees/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/general-position-oriented-trees/AUDIT.md)
-- source:
--   Chandran–Di Stefano–Erskine–Haritha–Thomas–Tuite, Problem 5.2, oriented-tree clause, https://arxiv.org/html/2604.15909#S5

import Definitions.hex_17.hex_18.Def_Prove2MeOrientedTreeGP

open Prove2MeOrientedTreeGP

open scoped BigOperators

theorem Prove2MeOrientedTreeGP.minimum_chain_partition {V : Type*} [Fintype V] (G : SimpleGraph V) (hG : G.IsTree)
    (E : V → V → Prop) (hE : Orientation G E) :
    IsLeast {c | ∃ P : Finset (Finset V), ChainPartition E P ∧ c=∑ B ∈ P, min 2 B.card} (gp E) := by sorry
