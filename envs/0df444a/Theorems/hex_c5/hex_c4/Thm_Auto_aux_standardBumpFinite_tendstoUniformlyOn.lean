-- Prove2me | Theorems.hex_c5.hex_c4.Thm_Auto_aux_standardBumpFinite_tendstoUniformlyOn
-- name    : Auto.aux_standardBumpFinite_tendstoUniformlyOn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:45:11.863767+00:00
-- url     : https://prove2.me/theorems/c5c44f00-c1da-455d-b262-f023c91b5bd5
-- title:
--   Auto: aux standard Bump Finite tendsto Uniformly On
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--   `standardBumpProperties_linfConvergence`, this transfers compact-uniform convergence of the sinc
--   product to compact-uniform convergence of the finite standard bumps.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2096-L2119
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L2096-L2119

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

theorem Auto.aux_standardBumpFinite_tendstoUniformlyOn (R : ℝ) (hR : 0 ≤ R) :
    TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) => standardBumpFinite n x)
      standardBump atTop (Set.Icc (-R) R) := by sorry
