-- Prove2me | Theorems.hex_83.hex_29.Thm_WeylAlgebra_of_inr_mul_comm
-- name    : WeylAlgebra.of_inr_mul_comm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:04:17.886066+00:00
-- url     : https://prove2.me/theorems/83299682-1800-442c-accc-a2b27869def2
-- title:
--   Weyl Algebra: of inr mul comm
-- statement:
--   The momentum generators pairwise commute.
--
--   Source: https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Defs.lean#L131-L133
-- source:
--   https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Defs.lean#L131-L133

module
public import Mathlib
public import Definitions.hex_06.hex_2c.Def_DixJac_Defs
set_option autoImplicit false
@[expose] public section
public section
open WeylAlgebra
variable (R : Type*) [CommRing R] (σ : Type*)
variable {σ}

theorem WeylAlgebra.of_inr_mul_comm (i j : σ) :
    of R (Sum.inr i) * of R (Sum.inr j) = of R (Sum.inr j) * of R (Sum.inr i) := by sorry
