-- Prove2me | Theorems.hex_55.hex_a0.Thm_Montgomery_liftF_subset
-- name    : Montgomery.liftF_subset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:59:54.532536+00:00
-- url     : https://prove2.me/theorems/55a01ac1-15aa-4db4-9aad-797eaf2b580e
-- title:
--   Montgomery: lift F subset
-- statement:
--   The Montgomery construction uses the lift F subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Clique.lean#L65-L66
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Clique.lean#L65-L66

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

theorem Montgomery.liftF_subset (T : Finset {x // x ∈ U}) : liftF U T ⊆ U := by sorry
