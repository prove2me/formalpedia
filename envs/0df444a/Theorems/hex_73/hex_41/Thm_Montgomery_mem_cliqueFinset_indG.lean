-- Prove2me | Theorems.hex_73.hex_41.Thm_Montgomery_mem_cliqueFinset_indG
-- name    : Montgomery.mem_cliqueFinset_indG
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:58:52.051802+00:00
-- url     : https://prove2.me/theorems/7341b416-b698-4605-9335-471bb2aece15
-- title:
--   Montgomery: mem clique Finset ind G
-- statement:
--   The Montgomery construction uses the mem clique Finset ind G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Clique.lean#L91-L98
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Clique.lean#L91-L98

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

theorem Montgomery.mem_cliqueFinset_indG {T : Finset {x // x ∈ U}} :
    T ∈ (indG G U).cliqueFinset r ↔ liftF U T ∈ G.cliqueFinset r := by sorry
