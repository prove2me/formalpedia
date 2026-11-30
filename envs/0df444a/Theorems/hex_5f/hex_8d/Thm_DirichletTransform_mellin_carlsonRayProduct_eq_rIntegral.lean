-- Prove2me | Theorems.hex_5f.hex_8d.Thm_DirichletTransform_mellin_carlsonRayProduct_eq_rIntegral
-- name    : DirichletTransform.mellin_carlsonRayProduct_eq_rIntegral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:36:38.686073+00:00
-- url     : https://prove2.me/theorems/5f8d493d-da04-5916-8fe0-99a20c9bd61e
-- title:
--   Dirichlet Transform: mellin carlson Ray Product eq r Integral
-- statement:
--   Carlson's Exercise 6.8-8: the ray representation with factors `1 + x zᵢ`.
--   This is the orientation needed in the proof of the associated-function recurrence.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/RayKernel.lean#L208-L230
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/RayKernel.lean#L208-L230

module
public import Definitions.hex_0d.hex_03.Def_Carlson_R_Relations
public import Definitions.hex_64.hex_d6.Def_Carlson_R_SingleIntegral_PositiveRay
public import Mathlib.Analysis.MellinTransform
public import Definitions.hex_80.hex_13.Def_Carlson_R_RayKernel
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory Filter Asymptotics
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.mellin_carlsonRayProduct_eq_rIntegral {a a' : ℂ} {b z : ι → ℂ}
    (ha : 0 < a.re) (ha' : 0 < a'.re) (hsum : a + a' = ∑ i, b i)
    (hb : b ∈ mvBetaConvergent) (hz : z ∈ carlsonRVariableDomain) :
    mellin (carlsonRayProduct (fun i => -b i) z) a =
      betaIntegral a a' * carlsonRIntegral (-a) b z := by sorry
