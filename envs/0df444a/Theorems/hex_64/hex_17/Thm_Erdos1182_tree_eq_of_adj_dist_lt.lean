-- Prove2me | Theorems.hex_64.hex_17.Thm_Erdos1182_tree_eq_of_adj_dist_lt
-- name    : Erdos1182.tree_eq_of_adj_dist_lt
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:56:52.381946+00:00
-- url     : https://prove2.me/theorems/641752cc-0784-52f4-8c28-9837967b56d0
-- title:
--   In a tree, every vertex has at most one neighbour closer to the root
-- statement:
--   In a tree, every vertex has at most one neighbour closer to the root.
--
--   _Role:_ part of the partial results on Erdős Problem 1182 (erdosproblems.com/1182) on Ramsey-good sparse graphs: R(K₃, G) ≥ 2n − 1, Chvátal's theorem that trees are good, and bounds on F(n). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem1182/Erdos1182/Basic.lean#L245-L261

import Mathlib
import Definitions.hex_23.hex_7f.Def_E1182_Basic

open Finset
open Erdos1182
variable {V : Type*} {T : SimpleGraph V}

theorem Erdos1182.tree_eq_of_adj_dist_lt (hT : T.IsTree) (r : V) {v w₁ w₂ : V} (h₁ : T.Adj v w₁)
    (h₂ : T.Adj v w₂) (hd₁ : T.dist r w₁ < T.dist r v) (hd₂ : T.dist r w₂ < T.dist r v) :
    w₁ = w₂ := by sorry
