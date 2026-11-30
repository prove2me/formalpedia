-- Prove2me | Theorems.hex_ce.hex_88.Thm_Montgomery_mem_liftF
-- name    : Montgomery.mem_liftF
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:57:51.554284+00:00
-- url     : https://prove2.me/theorems/ce8845ed-5a1c-405e-9ec4-c598ce3eb14e
-- title:
--   Montgomery: mem lift F
-- statement:
--   The Montgomery construction uses the mem lift F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Clique.lean#L54-L61
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Clique.lean#L54-L61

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

theorem Montgomery.mem_liftF {T : Finset {x // x ∈ U}} {x : V} :
    x ∈ liftF U T ↔ ∃ h : x ∈ U, (⟨x, h⟩ : {x // x ∈ U}) ∈ T := by sorry
