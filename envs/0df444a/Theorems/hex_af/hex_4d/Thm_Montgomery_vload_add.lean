-- Prove2me | Theorems.hex_af.hex_4d.Thm_Montgomery_vload_add
-- name    : Montgomery.vload_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T12:13:35.623235+00:00
-- url     : https://prove2.me/theorems/af4d7076-f6d3-5972-a9fe-069793ab5c41
-- title:
--   Montgomery: vload add
-- statement:
--   The Montgomery construction uses the vload add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Basic.lean#L103-L105
-- source:
--   https://github.com/jtraverso/montgomery-fractional-clique-decompositions/blob/c638d93a5dd3fc3758c1c09c44672e2c3d6e3ba9/Montgomery/Basic.lean#L103-L105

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

theorem Montgomery.vload_add (ψ φ : Finset V → ℝ) (p : V) :
    vload r G (ψ + φ) p = vload r G ψ p + vload r G φ p := by sorry
