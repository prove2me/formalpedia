-- Prove2me | Theorems.hex_b4.hex_35.Thm_Montgomery_load_extW
-- name    : Montgomery.load_extW
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:58:04.825957+00:00
-- url     : https://prove2.me/theorems/b4353ed2-97aa-5b0f-a544-5a456cb11f3c
-- title:
--   Montgomery: load ext W
-- statement:
--   The Montgomery construction uses the load ext W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Clique.lean#L104-L125
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Clique.lean#L104-L125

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

theorem Montgomery.load_extW (ψ : Finset {x // x ∈ U} → ℝ) {p q : V} (hp : p ∈ U) (hq : q ∈ U) :
    load r G (extW ψ) p q = load r (indG G U) ψ ⟨p, hp⟩ ⟨q, hq⟩ := by sorry
