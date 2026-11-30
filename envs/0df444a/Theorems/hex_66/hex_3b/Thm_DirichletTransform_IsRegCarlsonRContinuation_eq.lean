-- Prove2me | Theorems.hex_66.hex_3b.Thm_DirichletTransform_IsRegCarlsonRContinuation_eq
-- name    : DirichletTransform.IsRegCarlsonRContinuation.eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:11:40.40814+00:00
-- url     : https://prove2.me/theorems/663b7d53-07be-5266-9807-8d905aac64c6
-- title:
--   Is Reg Carlson RContinuation: eq
-- statement:
--   An entire regularized continuation of Carlson's `R_t`, if it exists, is unique.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Continuation.lean#L44-L47
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Continuation.lean#L44-L47

module
public import Definitions.hex_9b.hex_60.Def_Carlson_R_Integral
public import Definitions.hex_48.hex_ae.Def_Carlson_R_Continuation
public import Theorems.hex_15.hex_5b.Thm_DirichletTransform_IsRegCarlsonContinuation_eq

set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.IsRegCarlsonRContinuation.eq {t : ℂ} {z : ι → ℂ}
    {G H : (ι → ℂ) → ℂ} (hG : IsRegCarlsonRContinuation t z G)
    (hH : IsRegCarlsonRContinuation t z H) : G = H := by sorry
