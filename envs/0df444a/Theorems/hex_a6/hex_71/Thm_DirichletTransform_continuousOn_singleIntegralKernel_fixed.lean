-- Prove2me | Theorems.hex_a6.hex_71.Thm_DirichletTransform_continuousOn_singleIntegralKernel_fixed
-- name    : DirichletTransform.continuousOn_singleIntegralKernel_fixed
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:57:49.816188+00:00
-- url     : https://prove2.me/theorems/a671704a-0a1b-53cd-9980-436ad41b21d8
-- title:
--   Dirichlet Transform: continuous On single Integral Kernel fixed
-- statement:
--   At fixed Carlson variables in the slit plane, the product kernel is continuous on
--   the closed unit interval.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SingleIntegral/UnitInterval.lean#L102-L112
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/R/SingleIntegral/UnitInterval.lean#L102-L112

module
public import Definitions.hex_2b.hex_b8.Def_Carlson_R_SingleIntegral_Series
public import Definitions.hex_f2.hex_e0.Def_Carlson_R_SingleIntegral_UnitInterval
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.continuousOn_singleIntegralKernel_fixed
    (b : ι → ℂ) {z : ι → ℂ} (hz : z ∈ carlsonRSlitDomain) :
    ContinuousOn (singleIntegralKernel b z) (Set.Icc 0 1) := by sorry
