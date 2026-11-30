-- Prove2me | Theorems.hex_75.hex_d6.Thm_Montgomery_card_nbrIn_blowUp
-- name    : Montgomery.card_nbrIn_blowUp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:26:39.542243+00:00
-- url     : https://prove2.me/theorems/75d6f792-91e6-4fca-893e-f88608510cda
-- title:
--   Montgomery: card nbr In blow Up
-- statement:
--   The Montgomery construction uses the card nbr In blow Up property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/BlowUp.lean#L62-L65
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/BlowUp.lean#L62-L65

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

theorem Montgomery.card_nbrIn_blowUp {x : V} {i j : Fin r} (hj : j ≠ i) :
    #(nbrIn (blowUp G r) Prod.snd (x, i) j) = G.degree x := by sorry
