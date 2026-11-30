-- Prove2me | Theorems.hex_da.hex_42.Thm_Auto_aux_standardBumpFinite_tendstoUniformly
-- name    : Auto.aux_standardBumpFinite_tendstoUniformly
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T15:44:46.789058+00:00
-- url     : https://prove2.me/theorems/da426b55-480b-5b94-a457-64ed573a383f
-- title:
--   Auto: aux standard Bump Finite tendsto Uniformly
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--   `standardBumpProperties_linfConvergence`, this combines compact-uniform convergence with the
--   uniform two-sinc tail to obtain global uniform convergence.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2149-L2183
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2149-L2183

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section

theorem Auto.aux_standardBumpFinite_tendstoUniformly :
    TendstoUniformly (fun (n : ℕ) (x : ℝ) => standardBumpFinite n x)
      standardBump atTop := by sorry
