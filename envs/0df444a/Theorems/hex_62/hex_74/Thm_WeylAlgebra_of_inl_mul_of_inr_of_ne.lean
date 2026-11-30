-- Prove2me | Theorems.hex_62.hex_74.Thm_WeylAlgebra_of_inl_mul_of_inr_of_ne
-- name    : WeylAlgebra.of_inl_mul_of_inr_of_ne
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:04:14.440563+00:00
-- url     : https://prove2.me/theorems/627438ee-0456-55ea-bed3-736c555ed1b9
-- title:
--   Weyl Algebra: of inl mul of inr of ne
-- statement:
--   Position and momentum generators with distinct indices commute.
--
--   Source: https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Defs.lean#L136-L138
-- source:
--   https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Defs.lean#L136-L138

module
public import Mathlib
public import Definitions.hex_06.hex_2c.Def_DixJac_Defs
set_option autoImplicit false
@[expose] public section
public section
open WeylAlgebra
variable (R : Type*) [CommRing R] (σ : Type*)
variable {σ}

theorem WeylAlgebra.of_inl_mul_of_inr_of_ne {i j : σ} (h : i ≠ j) :
    of R (Sum.inl i) * of R (Sum.inr j) = of R (Sum.inr j) * of R (Sum.inl i) := by sorry
