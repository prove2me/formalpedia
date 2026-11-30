-- Prove2me | Theorems.hex_6e.hex_69.Thm_Montgomery_total_extW
-- name    : Montgomery.total_extW
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:58:36.171096+00:00
-- url     : https://prove2.me/theorems/6e694ed5-137d-4caa-9e99-1df2d8749401
-- title:
--   Montgomery: total ext W
-- statement:
--   The Montgomery construction uses the total ext W property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Clique.lean#L137-L154
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Clique.lean#L137-L154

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

theorem Montgomery.total_extW (ψ : Finset {x // x ∈ U} → ℝ) :
    total r G (extW ψ) = total r (indG G U) ψ := by sorry
