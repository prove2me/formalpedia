-- Prove2me | Theorems.hex_62.hex_9e.Thm_Parikh_bounded_witness
-- name    : Parikh.bounded_witness
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-22T09:51:39.244807+00:00
-- url     : https://prove2.me/theorems/629e36f8-8981-410a-be11-93afb0691417
-- title:
--   Parikh: bounded witness
-- statement:
--   The guaranteed exact witness also satisfies all four bounds (`thm:size-bound`).
--
--   Source: https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/Parikh/Construction.lean#L171-L185
-- source:
--   https://github.com/LeanPool/lean-pool/blob/e110decb9d02249d99fa85a144e6a659dea91440/LeanPool/Parikh/Construction.lean#L171-L185

module
public import Definitions.hex_90.hex_0a.Def_LeanPool_Parikh_Activation
public import Mathlib.Data.Nat.Log
public import Definitions.hex_8b.hex_d4.Def_LeanPool_Parikh_BoundedFamilySupport
public import Definitions.hex_57.hex_95.Def_LeanPool_Parikh_FiniteWitness
public import Definitions.hex_7f.hex_29.Def_LeanPool_Parikh_InsertionSequences
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Definitions.hex_55.hex_00.Def_LeanPool_Parikh_Construction
set_option autoImplicit true
@[expose] public section
public section
open Parikh

theorem Parikh.bounded_witness {T : Type*} [Fintype T] [DecidableEq T] (g : ContextFreeGrammar T) :
    ∃ W : Witness T, W.denotation = image g.language ∧ WithinBounds (grammarSize g) W := by sorry
