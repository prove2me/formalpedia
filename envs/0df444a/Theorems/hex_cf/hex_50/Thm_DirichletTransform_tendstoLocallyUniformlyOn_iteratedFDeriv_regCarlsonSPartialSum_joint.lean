-- Prove2me | Theorems.hex_cf.hex_50.Thm_DirichletTransform_tendstoLocallyUniformlyOn_iteratedFDeriv_regCarlsonSPartialSum_joint
-- name    : DirichletTransform.tendstoLocallyUniformlyOn_iteratedFDeriv_regCarlsonSPartialSum_joint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:21:38.499065+00:00
-- url     : https://prove2.me/theorems/cf503ed7-527f-52e2-a7ec-ae47f5a645ac
-- title:
--   Dirichlet Transform: tendsto Locally Uniformly On iterated FDeriv reg Carlson SPartial Sum joint
-- statement:
--   The iterated Fréchet derivatives of the partial sums converge in multilinear operator
--   norm, locally uniformly jointly in the parameters and nodes.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/S/Analytic.lean#L98-L104
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/S/Analytic.lean#L98-L104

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

theorem DirichletTransform.tendstoLocallyUniformlyOn_iteratedFDeriv_regCarlsonSPartialSum_joint (k : ℕ) :
    TendstoLocallyUniformlyOn (fun N => iteratedFDeriv ℂ k
      (fun q : Sum ι ι → ℂ => regCarlsonSPartialSum N (fun i => q (.inr i)) (fun i => q (.inl i))))
      (iteratedFDeriv ℂ k (fun q : Sum ι ι → ℂ =>
        regCarlsonSSeries (fun i => q (.inr i)) (fun i => q (.inl i)))) Filter.atTop Set.univ := by sorry
