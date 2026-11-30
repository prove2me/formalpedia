-- Prove2me | Theorems.hex_c7.hex_8a.Thm_ascPochhammerTransform_X_mul
-- name    : ascPochhammerTransform_X_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:17:41.64392+00:00
-- url     : https://prove2.me/theorems/c78a2699-41a6-4960-9fa2-459f9932c5b8
-- title:
--   asc Pochhammer Transform X mul: asc Pochhammer Transform X mul
-- statement:
--   The ascending Pochhammer transform intertwines multiplication by `X` with multiplication
--   by `X` followed by the shift `X ↦ X + 1`: `T (X * p) = X * (T p).comp (X + 1)`.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/PochhammerTransform.lean#L416-L429
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/PochhammerTransform.lean#L416-L429

module
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Algebra.Polynomial.Degree.Support
public import Mathlib.Algebra.Polynomial.Eval.SMul
public import Definitions.hex_e4.hex_32.Def_Pochhammer_PochhammerTransform
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
variable (R : Type*) [CommRing R]

theorem ascPochhammerTransform_X_mul (p : Polynomial R) :
    ascPochhammerTransform R (Polynomial.X * p) =
      Polynomial.X *
        (ascPochhammerTransform R p).comp (Polynomial.X + 1) := by sorry
