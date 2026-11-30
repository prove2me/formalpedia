-- Prove2me | Theorems.hex_88.hex_31.Thm_DirichletTransform_tendstoLocallyUniformlyOn_regCarlsonSPartialSum_joint
-- name    : DirichletTransform.tendstoLocallyUniformlyOn_regCarlsonSPartialSum_joint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T11:01:46.532292+00:00
-- url     : https://prove2.me/theorems/8831019d-9461-4b69-bd1c-41b73677850d
-- title:
--   Dirichlet Transform: tendsto Locally Uniformly On reg Carlson SPartial Sum joint
-- statement:
--   Carlson's partial sums converge locally uniformly jointly in all parameters and nodes.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/S/Analytic.lean#L65-L70
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/S/Analytic.lean#L65-L70

module
public import Definitions.hex_d5.hex_e4.Def_Carlson_S_Series
public import Definitions.hex_18.hex_1e.Def_Carlson_S_Analytic
set_option autoImplicit true
@[expose] public section
open Complex MeasureTheory ProbabilityTheory Filter Set
open scoped Classical Topology
public section
noncomputable section
open DirichletTransform
variable {ι : Type*} [Fintype ι]

theorem DirichletTransform.tendstoLocallyUniformlyOn_regCarlsonSPartialSum_joint :
    TendstoLocallyUniformlyOn (fun N (q : Sum ι ι → ℂ) =>
      regCarlsonSPartialSum N (fun i => q (.inr i)) (fun i => q (.inl i)))
      (fun q => regCarlsonSSeries (fun i => q (.inr i)) (fun i => q (.inl i)))
      Filter.atTop Set.univ := by sorry
