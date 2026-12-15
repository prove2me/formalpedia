-- Prove2me | Theorems.hex_bd.hex_a4.Thm_Erdos1182_tree_mem_ramseySet
-- name    : Erdos1182.tree_mem_ramseySet
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:56:54.342795+00:00
-- url     : https://prove2.me/theorems/bda44c33-4102-587c-affb-d8384e9e2408
-- title:
--   Chvátal's argument
-- statement:
--   Chvátal's argument: every tree on `n` vertices embeds in the complement of every triangle-free graph on `2n - 1` vertices.
--
--   _Role:_ part of the partial results on Erdős Problem 1182 (erdosproblems.com/1182) on Ramsey-good sparse graphs: R(K₃, G) ≥ 2n − 1, Chvátal's theorem that trees are good, and bounds on F(n). The precise statement is the Lean statement.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/5700d4418ce6c88fe01de4c2b3ab259c57c3ebc9/Problem1182/Erdos1182/Basic.lean#L265-L284

import Mathlib
import Definitions.hex_23.hex_7f.Def_E1182_Basic

open Finset
open Erdos1182

theorem Erdos1182.tree_mem_ramseySet {n : ℕ} (T : SimpleGraph (Fin n)) (hT : T.IsTree) :
    2 * n - 1 ∈ RamseySet T := by sorry
