-- Prove2me | Theorems.hex_cc.hex_ef.Thm_Auto_aux_sinc_standard_factors_hasProdUniformlyOn
-- name    : Auto.aux_sinc_standard_factors_hasProdUniformlyOn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:43:46.621024+00:00
-- url     : https://prove2.me/theorems/ccefedaf-b594-46d6-bf7d-dc1aac5ad592
-- title:
--   Auto: aux sinc standard factors has Prod Uniformly On
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--    `standardBumpProperties`, this
--   constructs the compact-uniform infinite product of the normalized sinc factors.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L552-L588
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L552-L588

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

theorem Auto.aux_sinc_standard_factors_hasProdUniformlyOn (R : ℝ) (hR : 0 ≤ R) :
    HasProdUniformlyOn
      (fun (i : ℕ) (x : ℝ) => Real.sinc ((Real.pi / 4) * x * ((2 : ℝ)⁻¹) ^ i))
      (fun x => ∏' i, Real.sinc ((Real.pi / 4) * x * ((2 : ℝ)⁻¹) ^ i))
      (Set.Icc (-R) R) := by sorry
