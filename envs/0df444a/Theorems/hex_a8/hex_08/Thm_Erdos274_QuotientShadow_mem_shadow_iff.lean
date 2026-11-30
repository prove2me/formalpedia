-- Prove2me | Theorems.hex_a8.hex_08.Thm_Erdos274_QuotientShadow_mem_shadow_iff
-- name    : Erdos274.QuotientShadow.mem_shadow_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:44:02.044213+00:00
-- url     : https://prove2.me/theorems/a80825ff-7f3a-5978-91e8-92a76f9e9b8c
-- title:
--   Quotient Shadow: mem shadow iff
-- statement:
--   The Quotient Shadow construction uses the mem shadow iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/QuotientShadow/Basic.lean#L49-L60
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/QuotientShadow/Basic.lean#L49-L60

module
public import Definitions.hex_dc.hex_90.Def_Erdos274_ExactCovering_Pieces
public import Definitions.hex_dc.hex_b0.Def_Erdos274_KnownCases_Solvable_OrbitUnionBound
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.GroupTheory.Index
public import Definitions.hex_b6.hex_17.Def_Erdos274_KnownCases_Solvable_QuotientShadow_Basic
set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open MulAction Finset
open scoped Pointwise
universe u v
open Erdos274.QuotientShadow
variable {G : Type u} [Group G] {ι : Type v} [Fintype ι]
open NormaliserSlice MassForm
variable [Fintype G] (C : Group.ExactCovering G ι) (F : Subgroup G)

theorem Erdos274.QuotientShadow.mem_shadow_iff {j : ι} {δ : G ⧸ F} :
    δ ∈ shadow C F j ↔ ∃ h ∈ C.parts j, ((C.reps j * h : G) : G ⧸ F) = δ := by sorry
