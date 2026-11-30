-- Prove2me | Theorems.hex_a0.hex_ca.Thm_P2M_WeylAlgebra_rep___03ac3c633eea
-- name    : P2M_WeylAlgebra_rep___03ac3c633eea
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:03:52.826618+00:00
-- url     : https://prove2.me/theorems/a0ca3766-b977-50dc-ac89-5e7f72051e7c
-- title:
--   P2 M Weyl Algebra rep   03ac3c633eea: P2 M Weyl Algebra rep   03ac3c633eea
-- statement:
--   On polynomials in the positions, `rep` is multiplication.
--
--   Source: https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Basic.lean#L231-L237
-- source:
--   https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Basic.lean#L231-L237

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

theorem P2M_WeylAlgebra_rep___03ac3c633eea (p : MvPolynomial σ R) : rep R σ (ι R σ p) = LinearMap.mulLeft R p := by sorry

alias «WeylAlgebra».«rep_ι» := P2M_WeylAlgebra_rep___03ac3c633eea
