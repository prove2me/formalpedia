-- Prove2me | Theorems.hex_4f.hex_33.Thm_GraphBlocks_eq_of_subset_cycle
-- name    : GraphBlocks.eq_of_subset_cycle
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T23:50:29.796128+00:00
-- url     : https://prove2.me/theorems/4f3337a5-6d7b-5bd7-83ec-3b89e4da9006
-- title:
--   Graph Blocks: eq of subset cycle
-- statement:
--   A nonseparable set with at least three vertices inside a connected set inducing an odd cycle
--   is the whole cycle.
--
--   Source: https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/Blocks.lean#L353-L373
-- source:
--   https://github.com/jtraverso/brooks/blob/b99e6f500256586626396de9c2d6fd4d96119d60/ChoosabilityLib/Blocks.lean#L353-L373

module
public import Mathlib
public import Definitions.hex_1c.hex_4d.Def_ChoosabilityLib_ErdosRubinTaylor
public import Definitions.hex_64.hex_32.Def_ChoosabilityLib_Blocks
set_option autoImplicit true
@[expose] public section
public section
open Finset SimpleGraph
open GraphBlocks
variable {V : Type*} (G : SimpleGraph V)
open ErdosRubinTaylor
variable {G}

theorem GraphBlocks.eq_of_subset_cycle [Finite V] {S B : Set V} (hS : IsNonseparable G S) (h3 : 3 ≤ S.ncard)
    (hSB : S ⊆ B) (hB : SConn G B) {n : ℕ} (hn : Odd n) (e : G.induce B ≃g cycleGraph n) :
    S = B := by sorry
