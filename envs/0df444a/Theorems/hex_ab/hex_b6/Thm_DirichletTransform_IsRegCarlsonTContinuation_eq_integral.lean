-- Prove2me | Theorems.hex_ab.hex_b6.Thm_DirichletTransform_IsRegCarlsonTContinuation_eq_integral
-- name    : DirichletTransform.IsRegCarlsonTContinuation.eq_integral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T22:09:17.335789+00:00
-- url     : https://prove2.me/theorems/abb6c279-8e07-52dc-a6c8-7dc93cddad0c
-- title:
--   Is Reg Carlson TContinuation: eq integral
-- statement:
--   A regularized T-continuation agrees with Carlson's native integral on its convergence
--   domain.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/T.lean#L132-L135
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/T.lean#L132-L135

module
public import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
public import Mathlib.Topology.Maps.Proper.Basic
public import Definitions.hex_28.hex_1c.Def_Carlson_T
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.IsRegCarlsonTContinuation.eq_integral {z : ι → ℂ} {G : (ι → ℂ) → ℂ}
    (hG : IsRegCarlsonTContinuation z G) {b : ι → ℂ}
    (hb : b ∈ mvBetaConvergent) : G b = regCarlsonTIntegral b z := by sorry
