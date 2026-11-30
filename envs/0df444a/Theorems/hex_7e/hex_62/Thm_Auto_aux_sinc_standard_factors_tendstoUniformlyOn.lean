-- Prove2me | Theorems.hex_7e.hex_62.Thm_Auto_aux_sinc_standard_factors_tendstoUniformlyOn
-- name    : Auto.aux_sinc_standard_factors_tendstoUniformlyOn
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:29:22.555559+00:00
-- url     : https://prove2.me/theorems/7e62ad09-9b9f-575d-a025-f9d8b23a0bf3
-- title:
--   Auto: aux sinc standard factors tendsto Uniformly On
-- statement:
--   For `Auto.standardBumpProperties` and the public theorem
--    `standardBumpProperties`, this
--   is the local-uniform convergence of the finite sinc products to their infinite product.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L595-L601
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean#L595-L601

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

theorem Auto.aux_sinc_standard_factors_tendstoUniformlyOn (R : ℝ) (hR : 0 ≤ R) :
    TendstoUniformlyOn
      (fun (n : ℕ) (x : ℝ) => ∏ i ∈ Finset.range n,
        Real.sinc ((Real.pi / 4) * x * ((2 : ℝ)⁻¹) ^ i))
      (fun x => ∏' i, Real.sinc ((Real.pi / 4) * x * ((2 : ℝ)⁻¹) ^ i))
      atTop (Set.Icc (-R) R) := by sorry
