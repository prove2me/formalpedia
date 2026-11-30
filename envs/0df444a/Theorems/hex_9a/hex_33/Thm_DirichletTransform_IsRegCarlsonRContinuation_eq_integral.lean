-- Prove2me | Theorems.hex_9a.hex_33.Thm_DirichletTransform_IsRegCarlsonRContinuation_eq_integral
-- name    : DirichletTransform.IsRegCarlsonRContinuation.eq_integral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:11:41.133779+00:00
-- url     : https://prove2.me/theorems/9a33b92b-d8b0-59b7-ab0f-b50e77cdbad2
-- title:
--   Is Reg Carlson RContinuation: eq integral
-- statement:
--   A regularized Carlson continuation agrees with the native integral on its convergence
--   domain.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Continuation.lean#L38-L41
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/Continuation.lean#L38-L41

module
public import Definitions.hex_9b.hex_60.Def_Carlson_R_Integral
public import Definitions.hex_48.hex_ae.Def_Carlson_R_Continuation
set_option autoImplicit true
@[expose] public section
open Complex ProbabilityTheory
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.IsRegCarlsonRContinuation.eq_integral {t : ℂ} {z : ι → ℂ}
    {G : (ι → ℂ) → ℂ} (hG : IsRegCarlsonRContinuation t z G)
    {b : ι → ℂ} (hb : b ∈ mvBetaConvergent) :
    G b = regCarlsonRIntegral t b z := by sorry
