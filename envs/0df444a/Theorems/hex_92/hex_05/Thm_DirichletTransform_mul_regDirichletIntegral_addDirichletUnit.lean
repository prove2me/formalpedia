-- Prove2me | Theorems.hex_92.hex_05.Thm_DirichletTransform_mul_regDirichletIntegral_addDirichletUnit
-- name    : DirichletTransform.mul_regDirichletIntegral_addDirichletUnit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:48:00.423752+00:00
-- url     : https://prove2.me/theorems/92058891-bdf3-4ef3-b85e-89360f249ffc
-- title:
--   Dirichlet Transform: mul reg Dirichlet Integral add Dirichlet Unit
-- statement:
--   Integral form of the regularized one-coordinate parameter-shift identity.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/ParameterShift.lean#L79-L89
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Dirichlet/ParameterShift.lean#L79-L89

module
public import Definitions.hex_14.hex_4c.Def_Dirichlet_Complex
public import Definitions.hex_ed.hex_e4.Def_Dirichlet_ParameterShift
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.mul_regDirichletIntegral_addDirichletUnit {b : ι → ℂ}
    (hb : b ∈ mvBetaConvergent) (i : ι) (f : (ι → ℝ) → ℂ) :
    b i * regDirichletIntegral (addDirichletUnit b i) f =
      regDirichletIntegral b (fun u ↦ (u i : ℂ) * f u) := by sorry
