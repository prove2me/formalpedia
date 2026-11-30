-- Prove2me | Theorems.hex_a7.hex_7a.Thm_DirichletTransform_regCarlsonRContinued_euler
-- name    : DirichletTransform.regCarlsonRContinued_euler
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:11:37.251619+00:00
-- url     : https://prove2.me/theorems/a77a49f8-ba26-5d11-a305-5ecb93460045
-- title:
--   Dirichlet Transform: reg Carlson RContinued euler
-- statement:
--   Euler's transformation (Carlson 6.8-3), entire in the exponent and every
--   Dirichlet parameter. No Gamma-regularity or convergence assumptions are needed.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/EulerTransform.lean#L85-L142
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/EulerTransform.lean#L85-L142

module
public import Definitions.hex_d6.hex_e9.Def_Carlson_R_SingleIntegral_Continuation
public import Definitions.hex_67.hex_14.Def_Carlson_R_JointParameter
public import Definitions.hex_f5.hex_d1.Def_Carlson_R_SlitJointAnalytic
public import Definitions.hex_69.hex_cc.Def_Carlson_R_EulerTransform
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.regCarlsonRContinued_euler (t : ℂ) (b : ι → ℂ)
    {z : ι → ℂ} (hz : z ∈ carlsonRVariableDomain) :
    regCarlsonRContinued t z hz b =
      (∏ i, z i ^ (-b i)) * regCarlsonRContinued (-(∑ i, b i) - t)
        (fun i => (z i)⁻¹) (carlsonRVariableDomain_inv hz) b := by sorry
