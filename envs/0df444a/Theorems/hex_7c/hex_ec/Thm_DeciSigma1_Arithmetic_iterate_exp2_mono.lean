-- Prove2me | Theorems.hex_7c.hex_ec.Thm_DeciSigma1_Arithmetic_iterate_exp2_mono
-- name    : DeciSigma1.Arithmetic.iterate_exp2_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T12:38:44.706066+00:00
-- url     : https://prove2.me/theorems/7cecc3b9-2154-4e1b-a3c5-5fed5aadd009
-- title:
--   Arithmetic: iterate exp2 mono
-- statement:
--   Every fixed-height iterate is increasing in its argument.
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/DeciSigma1/Arithmetic/ElementaryBounds.lean#L52-L52
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/DeciSigma1/Arithmetic/ElementaryBounds.lean#L52-L52

module
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Order.Iterate
public import Mathlib.Algebra.Group.Nat.Defs
public import Mathlib.Order.Monotone.Defs
public import Definitions.hex_1a.hex_04.Def_LeanPool_DeciSigma1_Arithmetic_ElementaryBounds
set_option autoImplicit true
@[expose] public section
public section
open DeciSigma1 DeciSigma1.Arithmetic

theorem DeciSigma1.Arithmetic.iterate_exp2_mono (h : ℕ) : Monotone (exp2^[h]) := by sorry
