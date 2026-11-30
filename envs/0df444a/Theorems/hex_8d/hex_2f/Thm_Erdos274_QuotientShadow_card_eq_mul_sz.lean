-- Prove2me | Theorems.hex_8d.hex_2f.Thm_Erdos274_QuotientShadow_card_eq_mul_sz
-- name    : Erdos274.QuotientShadow.card_eq_mul_sz
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T13:59:06.789723+00:00
-- url     : https://prove2.me/theorems/8d2fb356-e574-58e3-8c12-297211ff5f35
-- title:
--   Quotient Shadow: card eq mul sz
-- statement:
--   The Quotient Shadow construction uses the card eq mul sz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/QuotientShadow/Basic.lean#L39-L41
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/KnownCases/Solvable/QuotientShadow/Basic.lean#L39-L41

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

theorem Erdos274.QuotientShadow.card_eq_mul_sz (j : ι) :
    Nat.card (C.parts j) = Nat.card (C.parts j ⊓ F : Subgroup G) * sz C F j := by sorry
