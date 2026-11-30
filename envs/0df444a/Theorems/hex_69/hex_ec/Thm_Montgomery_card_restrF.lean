-- Prove2me | Theorems.hex_69.hex_ec.Thm_Montgomery_card_restrF
-- name    : Montgomery.card_restrF
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:03:15.250001+00:00
-- url     : https://prove2.me/theorems/69ec0a3b-db54-5840-aa4e-8db8ee5a009b
-- title:
--   Montgomery: card restr F
-- statement:
--   The Montgomery construction uses the card restr F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Clique.lean#L88-L89
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Clique.lean#L88-L89

module
public import Definitions.hex_01.hex_51.Def_Montgomery_MoveAll
public import Definitions.hex_c5.hex_66.Def_Montgomery_Clique
set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}
variable (U : Finset V)
variable {U}

theorem Montgomery.card_restrF {T : Finset V} (hT : T ⊆ U) : #(restrF U T) = #T := by sorry
