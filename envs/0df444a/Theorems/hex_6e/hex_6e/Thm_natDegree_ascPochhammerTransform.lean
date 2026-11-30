-- Prove2me | Theorems.hex_6e.hex_6e.Thm_natDegree_ascPochhammerTransform
-- name    : natDegree_ascPochhammerTransform
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T02:17:33.343064+00:00
-- url     : https://prove2.me/theorems/6e6e8ae4-cd1f-5010-813b-889445463b4e
-- title:
--   nat Degree asc Pochhammer Transform: nat Degree asc Pochhammer Transform
-- statement:
--   The natural degree of a polynomial is preserved under the ascending
--   Pochhammer transform.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/PochhammerTransform.lean#L355-L374
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Pochhammer/PochhammerTransform.lean#L355-L374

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

theorem natDegree_ascPochhammerTransform (p : Polynomial R) :
    (ascPochhammerTransform R p).natDegree = p.natDegree := by sorry
