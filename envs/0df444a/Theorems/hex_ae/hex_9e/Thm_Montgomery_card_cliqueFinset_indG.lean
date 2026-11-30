-- Prove2me | Theorems.hex_ae.hex_9e.Thm_Montgomery_card_cliqueFinset_indG
-- name    : Montgomery.card_cliqueFinset_indG
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:58:55.598235+00:00
-- url     : https://prove2.me/theorems/ae9e7ddd-714e-4b07-82be-febf7a1938c8
-- title:
--   Montgomery: card clique Finset ind G
-- statement:
--   The Montgomery construction uses the card clique Finset ind G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Clique.lean#L156-L169
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Clique.lean#L156-L169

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

theorem Montgomery.card_cliqueFinset_indG :
    #((indG G U).cliqueFinset r) = #{K ∈ G.cliqueFinset r | K ⊆ U} := by sorry
