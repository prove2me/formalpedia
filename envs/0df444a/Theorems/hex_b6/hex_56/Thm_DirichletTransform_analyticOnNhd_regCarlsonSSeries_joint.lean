-- Prove2me | Theorems.hex_b6.hex_56.Thm_DirichletTransform_analyticOnNhd_regCarlsonSSeries_joint
-- name    : DirichletTransform.analyticOnNhd_regCarlsonSSeries_joint
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:59:23.926763+00:00
-- url     : https://prove2.me/theorems/b6567b06-9f95-56ed-aeb9-77169f02520e
-- title:
--   Dirichlet Transform: analytic On Nhd reg Carlson SSeries joint
-- statement:
--   The continued S-function is jointly entire in parameters and nodes, by locally uniform
--   convergence of the R-polynomial expansion. A sum index encodes the two vectors.
--
--   Source: https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/S/Analytic.lean#L52-L56
-- source:
--   https://github.com/bjbraams/lean-codes/blob/b7ed9a789ef8f1dea50cf82e29b7aded2b07b097/Carlson/S/Analytic.lean#L52-L56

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

theorem DirichletTransform.analyticOnNhd_regCarlsonSSeries_joint :
    AnalyticOnNhd ℂ (fun q : Sum ι ι → ℂ =>
      regCarlsonSSeries (fun i => q (.inr i)) (fun i => q (.inl i))) Set.univ := by sorry
