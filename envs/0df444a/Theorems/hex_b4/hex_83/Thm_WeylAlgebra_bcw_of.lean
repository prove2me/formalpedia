-- Prove2me | Theorems.hex_b4.hex_83.Thm_WeylAlgebra_bcw_of
-- name    : WeylAlgebra.bcw_of
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:15:21.295014+00:00
-- url     : https://prove2.me/theorems/b4835e45-8379-46f8-acb7-cf92762d3ec6
-- title:
--   Weyl Algebra: bcw of
-- statement:
--   The Weyl Algebra construction uses the bcw of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Construction.lean#L173-L177
-- source:
--   https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Construction.lean#L173-L177

module
public import Definitions.hex_f1.hex_9c.Def_DixJac_Faithful
public import Definitions.hex_e9.hex_86.Def_DixJac_Construction
set_option autoImplicit false
@[expose] public section
public section
open MvPolynomial
open WeylAlgebra
variable {R : Type*} [CommRing R] {σ : Type*} [Fintype σ]
variable [DecidableEq σ] (F : MvPolynomial.RegularFunction R σ σ)
variable {F}

theorem WeylAlgebra.bcw_of (hJ : IsUnit F.Jacobian.det) (v : σ ⊕ σ) :
    bcw hJ (of R v) = bcwGen (F := F) F.Jacobian⁻¹ v := by sorry
