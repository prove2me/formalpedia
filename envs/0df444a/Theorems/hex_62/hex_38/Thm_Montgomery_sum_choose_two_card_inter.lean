-- Prove2me | Theorems.hex_62.hex_38.Thm_Montgomery_sum_choose_two_card_inter
-- name    : Montgomery.sum_choose_two_card_inter
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:04:21.722235+00:00
-- url     : https://prove2.me/theorems/62385d73-e667-4d09-8955-54a451f6d5bf
-- title:
--   Montgomery: sum choose two card inter
-- statement:
--   The Montgomery construction uses the sum choose two card inter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Main.lean#L85-L94
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Main.lean#L85-L94

module
public import Definitions.hex_c5.hex_66.Def_Montgomery_Clique
public import Definitions.hex_90.hex_63.Def_Montgomery_Main
set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj] {part : V → Fin r}

theorem Montgomery.sum_choose_two_card_inter (K' : Finset V) :
    ∑ K ∈ G.cliqueFinset r, (#(K' ∩ K)).choose 2 =
      ∑ e ∈ K'.powersetCard 2, #{K ∈ G.cliqueFinset r | e ⊆ K} := by sorry
