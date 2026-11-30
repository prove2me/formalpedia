-- Prove2me | Theorems.hex_b5.hex_f5.Thm_WeylAlgebra_of_inl_mul_comm
-- name    : WeylAlgebra.of_inl_mul_comm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:04:14.523609+00:00
-- url     : https://prove2.me/theorems/b5f5a954-694a-4395-a2da-7e9b6807fd2b
-- title:
--   Weyl Algebra: of inl mul comm
-- statement:
--   The position generators pairwise commute.
--
--   Source: https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Defs.lean#L126-L128
-- source:
--   https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Defs.lean#L126-L128

module
public import Mathlib
public import Definitions.hex_06.hex_2c.Def_DixJac_Defs
set_option autoImplicit false
@[expose] public section
public section
open WeylAlgebra
variable (R : Type*) [CommRing R] (σ : Type*)
variable {σ}

theorem WeylAlgebra.of_inl_mul_comm (i j : σ) :
    of R (Sum.inl i) * of R (Sum.inl j) = of R (Sum.inl j) * of R (Sum.inl i) := by sorry
