-- Prove2me | Theorems.hex_97.hex_c3.Thm_DirichletTransform_IsRegCarlsonTContinuation_analyticOnNhd
-- name    : DirichletTransform.IsRegCarlsonTContinuation.analyticOnNhd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:33:11.149365+00:00
-- url     : https://prove2.me/theorems/97c366fe-e810-5fd4-8b59-3b448826e065
-- title:
--   Is Reg Carlson TContinuation: analytic On Nhd
-- statement:
--   A regularized T-continuation is entire in the Dirichlet parameters.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/T.lean#L126-L128
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/T.lean#L126-L128

module
public import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
public import Mathlib.Topology.Maps.Proper.Basic
public import Definitions.hex_28.hex_1c.Def_Carlson_T
public import Theorems.hex_17.hex_50.Thm_DirichletTransform_IsRegCarlsonContinuation_analyticOnNhd

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.IsRegCarlsonTContinuation.analyticOnNhd {z : ι → ℂ} {G : (ι → ℂ) → ℂ}
    (hG : IsRegCarlsonTContinuation z G) : AnalyticOnNhd ℂ G Set.univ := by sorry
