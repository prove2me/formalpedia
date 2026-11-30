-- Prove2me | Theorems.hex_ac.hex_fa.Thm_Erdos274_NormaliserSlice_mul_mem_cell
-- name    : Erdos274.NormaliserSlice.mul_mem_cell
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:04:25.155099+00:00
-- url     : https://prove2.me/theorems/acfa2796-85d1-5fa9-8d98-b76a0128c22b
-- title:
--   Normaliser Slice: mul mem cell
-- statement:
--   A cell is closed under right multiplication by its subgroup.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/ExactCovering/Cells.lean#L41-L44
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/ExactCovering/Cells.lean#L41-L44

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

theorem Erdos274.NormaliserSlice.mul_mem_cell {i : ι} {x h : G} (hx : x ∈ C.reps i • (C.parts i : Set G))
    (hh : h ∈ C.parts i) : x * h ∈ C.reps i • (C.parts i : Set G) := by sorry
