-- Prove2me | Theorems.hex_99.hex_bb.Thm_Montgomery_total_sub
-- name    : Montgomery.total_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:06:57.804986+00:00
-- url     : https://prove2.me/theorems/99bb13d2-70b0-4e30-8a9c-454fad344883
-- title:
--   Montgomery: total sub
-- statement:
--   The Montgomery construction uses the total sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Basic.lean#L120-L122
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Basic.lean#L120-L122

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

theorem Montgomery.total_sub (ψ φ : Finset V → ℝ) :
    total r G (ψ - φ) = total r G ψ - total r G φ := by sorry
