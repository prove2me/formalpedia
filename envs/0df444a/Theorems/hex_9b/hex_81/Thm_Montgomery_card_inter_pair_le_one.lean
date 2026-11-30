-- Prove2me | Theorems.hex_9b.hex_81.Thm_Montgomery_card_inter_pair_le_one
-- name    : Montgomery.card_inter_pair_le_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:53:54.296125+00:00
-- url     : https://prove2.me/theorems/9b81f172-31bb-49d2-9b8d-87f3864ba13b
-- title:
--   Montgomery: card inter pair le one
-- statement:
--   The Montgomery construction uses the card inter pair le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Move.lean#L101-L109
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Move.lean#L101-L109

module
public import Definitions.hex_e6.hex_bb.Def_Montgomery_Gadgets
public import Definitions.hex_06.hex_55.Def_Montgomery_Split
public import Definitions.hex_7d.hex_2a.Def_Montgomery_Move
set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}

theorem Montgomery.card_inter_pair_le_one {K : Finset V}
    (hK : ∀ x ∈ K, ∀ y ∈ K, part x = part y → x = y) {a b : V} (hab : part a = part b) :
    #(K ∩ {a, b}) ≤ 1 := by sorry
