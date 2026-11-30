-- Prove2me | Theorems.hex_b1.hex_f1.Thm_WeylAlgebra_commutator_of_inl_of_inr_self
-- name    : WeylAlgebra.commutator_of_inl_of_inr_self
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T23:04:30.913512+00:00
-- url     : https://prove2.me/theorems/b1f17dec-f36d-488f-aeaf-3be83ab177a4
-- title:
--   Weyl Algebra: commutator of inl of inr self
-- statement:
--   The canonical commutation relation in commutator form: `[x i, y i] = 1`.
--
--   Source: https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Defs.lean#L147-L149
-- source:
--   https://github.com/zblore/fc-dixmier-jacobian/blob/14d09da17dc21fa0a5532b3153ef50a3b87fe4a8/DixJac/Defs.lean#L147-L149

module
public import Mathlib
public import Definitions.hex_06.hex_2c.Def_DixJac_Defs
set_option autoImplicit false
@[expose] public section
public section
open WeylAlgebra
variable (R : Type*) [CommRing R] (σ : Type*)
variable {σ}

theorem WeylAlgebra.commutator_of_inl_of_inr_self (i : σ) :
    of R (Sum.inl i) * of R (Sum.inr i) - of R (Sum.inr i) * of R (Sum.inl i) = 1 := by sorry
