-- Prove2me | Theorems.hex_c1.hex_f9.Thm_DirichletTransform_integrableOn_carlsonRayDerivative
-- name    : DirichletTransform.integrableOn_carlsonRayDerivative
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:36:30.384065+00:00
-- url     : https://prove2.me/theorems/c1f9180b-61c3-5d58-b86a-ac328ea9ed69
-- title:
--   Dirichlet Transform: integrable On carlson Ray Derivative
-- statement:
--   The ray derivative is absolutely integrable in the boundary-vanishing strip.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/RayKernel.lean#L175-L189
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/RayKernel.lean#L175-L189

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

theorem DirichletTransform.integrableOn_carlsonRayDerivative (c : ι → ℂ) {z : ι → ℂ}
    (hz : z ∈ carlsonRVariableDomain) {a : ℂ}
    (ha : 0 < a.re) (ha' : a.re + (∑ i, c i).re < 0) :
    IntegrableOn (carlsonRayDerivative a c z) (Set.Ioi 0) := by sorry
