-- Prove2me | Theorems.hex_51.hex_93.Thm_Montgomery_load_eq_zero_of_not_adj
-- name    : Montgomery.load_eq_zero_of_not_adj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T11:07:12.692262+00:00
-- url     : https://prove2.me/theorems/51933d37-4658-411d-8477-8ea72a4350bd
-- title:
--   Montgomery: load eq zero of not adj
-- statement:
--   The Montgomery construction uses the load eq zero of not adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Basic.lean#L138-L144
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Basic.lean#L138-L144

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

theorem Montgomery.load_eq_zero_of_not_adj (ψ : Finset V → ℝ) {p q : V} (hne : p ≠ q) (h : ¬ G.Adj p q) :
    load r G ψ p q = 0 := by sorry
