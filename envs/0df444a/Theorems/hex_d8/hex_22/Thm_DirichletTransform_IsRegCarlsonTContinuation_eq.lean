-- Prove2me | Theorems.hex_d8.hex_22.Thm_DirichletTransform_IsRegCarlsonTContinuation_eq
-- name    : DirichletTransform.IsRegCarlsonTContinuation.eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T13:58:06.24043+00:00
-- url     : https://prove2.me/theorems/d822018f-1d7a-54ee-a328-3a008903f766
-- title:
--   Is Reg Carlson TContinuation: eq
-- statement:
--   The entire regularized continuation of T, if it exists, is unique.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/T.lean#L138-L141
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/T.lean#L138-L141

module
public import Definitions.hex_83.hex_70.Def_Dirichlet_Average_Continuation
public import Mathlib.Topology.Maps.Proper.Basic
public import Definitions.hex_28.hex_1c.Def_Carlson_T
public import Theorems.hex_15.hex_5b.Thm_DirichletTransform_IsRegCarlsonContinuation_eq

set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.IsRegCarlsonTContinuation.eq {z : ι → ℂ} {G H : (ι → ℂ) → ℂ}
    (hG : IsRegCarlsonTContinuation z G) (hH : IsRegCarlsonTContinuation z H) :
    G = H := by sorry
