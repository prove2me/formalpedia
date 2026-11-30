-- Prove2me | Theorems.hex_c1.hex_f8.Thm_Erdos274_NormaliserSlice_eq_of_mem_cell
-- name    : Erdos274.NormaliserSlice.eq_of_mem_cell
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:31:26.708076+00:00
-- url     : https://prove2.me/theorems/c1f8bd99-bffe-4182-87c6-c65857ad6c7f
-- title:
--   Normaliser Slice: eq of mem cell
-- statement:
--   Two cells sharing a point are the same cell.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/ExactCovering/Cells.lean#L35-L38
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/ExactCovering/Cells.lean#L35-L38

module
public import Definitions.hex_fe.hex_c3.Def_Erdos274_Defs
public import Mathlib.Algebra.Group.Pointwise.Set.Card
public import Definitions.hex_ce.hex_58.Def_Erdos274_ExactCovering_Cells
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Finset
open scoped Pointwise
universe u v
open Erdos274.NormaliserSlice
variable {G : Type u} [Group G] {ι : Type v} [Fintype ι]
variable (C : Group.ExactCovering G ι)

theorem Erdos274.NormaliserSlice.eq_of_mem_cell {i j : ι} {x : G} (hi : x ∈ C.reps i • (C.parts i : Set G))
    (hj : x ∈ C.reps j • (C.parts j : Set G)) : i = j := by sorry
