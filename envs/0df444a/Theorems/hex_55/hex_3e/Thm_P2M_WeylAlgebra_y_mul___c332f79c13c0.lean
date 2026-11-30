-- Prove2me | Theorems.hex_55.hex_3e.Thm_P2M_WeylAlgebra_y_mul___c332f79c13c0
-- name    : P2M_WeylAlgebra_y_mul___c332f79c13c0
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T05:56:18.400414+00:00
-- url     : https://prove2.me/theorems/553e2191-30b4-52fb-9f23-fe73ede5ecee
-- title:
--   P2 M Weyl Algebra y mul   c332f79c13c0: P2 M Weyl Algebra y mul   c332f79c13c0
-- statement:
--   Moving a momentum generator to the right past a polynomial in the positions:
--   `y j * ι p = ι p * y j - ι (∂_j p)`.
--
--   Source: https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Basic.lean#L127-L148
-- source:
--   https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Basic.lean#L127-L148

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

theorem P2M_WeylAlgebra_y_mul___c332f79c13c0 (j : σ) (p : MvPolynomial σ R) :
    y R j * ι R σ p = ι R σ p * y R j - ι R σ (pderiv j p) := by sorry

alias «WeylAlgebra».«y_mul_ι» := P2M_WeylAlgebra_y_mul___c332f79c13c0
