-- Prove2me | Theorems.hex_a9.hex_51.Thm_Montgomery_card_P_blowUp
-- name    : Montgomery.card_P_blowUp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:09:54.218254+00:00
-- url     : https://prove2.me/theorems/a9514587-bb44-4651-87a7-a0a4bf8fde8c
-- title:
--   Montgomery: card P blow Up
-- statement:
--   The Montgomery construction uses the card P blow Up property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/BlowUp.lean#L45-L49
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/BlowUp.lean#L45-L49

module
public import Definitions.hex_90.hex_63.Def_Montgomery_Main
public import Definitions.hex_1a.hex_48.Def_Montgomery_BlowUp
set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem Montgomery.card_P_blowUp (i : Fin r) : #(P (Prod.snd : V × Fin r → Fin r) i) = Fintype.card V := by sorry
