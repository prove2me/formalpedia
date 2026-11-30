-- Prove2me | Theorems.hex_a4.hex_a4.Thm_Montgomery_exists_fracDecomp_of_blowUp
-- name    : Montgomery.exists_fracDecomp_of_blowUp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:12:42.578863+00:00
-- url     : https://prove2.me/theorems/a4a472f1-f01a-5349-83c8-b380a6b92e3e
-- title:
--   Montgomery: exists frac Decomp of blow Up
-- statement:
--   Averaging a fractional decomposition of the blow-up over the fibres.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/BlowUp.lean#L110-L190
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/BlowUp.lean#L110-L190

module
public import Definitions.hex_90.hex_63.Def_Montgomery_Main
public import Definitions.hex_1a.hex_48.Def_Montgomery_BlowUp
set_option autoImplicit true
@[expose] public section
public section
open Montgomery
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {r : ℕ}
variable {G : SimpleGraph V} [DecidableRel G.Adj]

theorem Montgomery.exists_fracDecomp_of_blowUp (hr : 2 ≤ r) {ŵ : Finset (V × Fin r) → ℝ}
    (hŵ0 : ∀ t, 0 ≤ ŵ t) (hŵ : ∀ a b, (blowUp G r).Adj a b → load r (blowUp G r) ŵ a b = 1) :
    ∃ w : Finset V → ℝ, (∀ t, 0 ≤ w t) ∧ ∀ p q, G.Adj p q → load r G w p q = 1 := by sorry
