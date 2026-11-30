-- Prove2me | Theorems.hex_a4.hex_2a.Thm_WeylAlgebra_rep_x_apply
-- name    : WeylAlgebra.rep_x_apply
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:56:16.612275+00:00
-- url     : https://prove2.me/theorems/a42a0de5-87fd-5a6b-8093-da33824d9943
-- title:
--   Weyl Algebra: rep x apply
-- statement:
--   The Weyl Algebra construction uses the rep x apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Basic.lean#L223-L224
-- source:
--   https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Basic.lean#L223-L224

module
public import Definitions.hex_06.hex_2c.Def_DixJac_Defs
public import Definitions.hex_55.hex_29.Def_DixJac_Basic
set_option autoImplicit false
@[expose] public section
public section
open MvPolynomial
open WeylAlgebra
variable (R : Type*) [CommRing R] {σ : Type*}
variable {R}
variable (R σ)
variable {R σ}
variable (R σ)
variable {R σ}

theorem WeylAlgebra.rep_x_apply (i : σ) (p : MvPolynomial σ R) : rep R σ (x R i) p = X i * p := by sorry
