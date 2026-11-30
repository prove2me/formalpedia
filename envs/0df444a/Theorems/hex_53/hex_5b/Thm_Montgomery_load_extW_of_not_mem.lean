-- Prove2me | Theorems.hex_53.hex_5b.Thm_Montgomery_load_extW_of_not_mem
-- name    : Montgomery.load_extW_of_not_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:58:34.978329+00:00
-- url     : https://prove2.me/theorems/535b0a90-bef3-4339-9f4f-75cea818e1a6
-- title:
--   Montgomery: load ext W of not mem
-- statement:
--   The Montgomery construction uses the load ext W of not mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Clique.lean#L127-L135
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Clique.lean#L127-L135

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

theorem Montgomery.load_extW_of_not_mem (ψ : Finset {x // x ∈ U} → ℝ) {p q : V}
    (h : ¬ (p ∈ U ∧ q ∈ U)) : load r G (extW ψ) p q = 0 := by sorry
