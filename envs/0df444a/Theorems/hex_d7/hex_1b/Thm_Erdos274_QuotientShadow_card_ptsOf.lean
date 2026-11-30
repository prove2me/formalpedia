-- Prove2me | Theorems.hex_d7.hex_1b.Thm_Erdos274_QuotientShadow_card_ptsOf
-- name    : Erdos274.QuotientShadow.card_ptsOf
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T14:04:34.185465+00:00
-- url     : https://prove2.me/theorems/d71b9b36-1ad5-4684-8671-6bf28d818535
-- title:
--   Quotient Shadow: card pts Of
-- statement:
--   The Quotient Shadow construction uses the card pts Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/ExactCovering/Cells.lean#L81-L91
-- source:
--   https://github.com/Jostamon/erdos274-hs-solvable/blob/d701decf37c225a3e5326fade4bd92121b1f93d4/Erdos274/ExactCovering/Cells.lean#L81-L91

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
open Erdos274.QuotientShadow
variable {G : Type u} [Group G] {ι : Type v} [Fintype ι]
variable [Fintype G] (C : Group.ExactCovering G ι)

theorem Erdos274.QuotientShadow.card_ptsOf (T : Finset ι) : (ptsOf C T).card = ∑ i ∈ T, Nat.card (C.parts i) := by sorry
