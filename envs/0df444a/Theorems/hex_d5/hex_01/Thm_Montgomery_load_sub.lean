-- Prove2me | Theorems.hex_d5.hex_01.Thm_Montgomery_load_sub
-- name    : Montgomery.load_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:06:12.220098+00:00
-- url     : https://prove2.me/theorems/d5015e0c-98e7-4251-b3ae-d5d7e346c3ef
-- title:
--   Montgomery: load sub
-- statement:
--   The Montgomery construction uses the load sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Basic.lean#L78-L80
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Basic.lean#L78-L80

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

theorem Montgomery.load_sub (ψ φ : Finset V → ℝ) (p q : V) :
    load r G (ψ - φ) p q = load r G ψ p q - load r G φ p q := by sorry
