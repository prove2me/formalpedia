-- Prove2me | Theorems.hex_b0.hex_94.Thm_Montgomery_total_smul
-- name    : Montgomery.total_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T10:24:48.936786+00:00
-- url     : https://prove2.me/theorems/b094b5a3-acc0-42c9-be14-698d7ea2db57
-- title:
--   Montgomery: total smul
-- statement:
--   The Montgomery construction uses the total smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Basic.lean#L111-L113
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Basic.lean#L111-L113

module
public import Mathlib
public import Definitions.hex_ef.hex_6e.Def_Montgomery_Basic
set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem Montgomery.total_smul (c : ℝ) (ψ : Finset V → ℝ) :
    total r G (c • ψ) = c * total r G ψ := by sorry
