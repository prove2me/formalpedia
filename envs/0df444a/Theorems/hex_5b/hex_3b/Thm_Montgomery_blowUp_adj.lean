-- Prove2me | Theorems.hex_5b.hex_3b.Thm_Montgomery_blowUp_adj
-- name    : Montgomery.blowUp_adj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:08:05.954802+00:00
-- url     : https://prove2.me/theorems/5b3be2aa-9501-54a9-bf27-4578a73b3db1
-- title:
--   Montgomery: blow Up adj
-- statement:
--   The Montgomery construction uses the blow Up adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/BlowUp.lean#L40-L41
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/BlowUp.lean#L40-L41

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

theorem Montgomery.blowUp_adj {a b : V × Fin r} : (blowUp G r).Adj a b ↔ a.2 ≠ b.2 ∧ G.Adj a.1 b.1 := by sorry
