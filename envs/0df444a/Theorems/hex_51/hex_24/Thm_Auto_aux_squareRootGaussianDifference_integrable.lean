-- Prove2me | Theorems.hex_51.hex_24.Thm_Auto_aux_squareRootGaussianDifference_integrable
-- name    : Auto.aux_squareRootGaussianDifference_integrable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:14:27.453137+00:00
-- url     : https://prove2.me/theorems/5124b768-d37a-5e7f-87f8-65584c27eae9
-- title:
--   Auto: aux square Root Gaussian Difference integrable
-- statement:
--   This auxiliary lemma supplies the integrability needed to identify the manuscript's
--   cosine-integral definition of `s(a,j)` with the inverse Fourier transform in the diagonal
--   square-root estimate.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L86-L122
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L86-L122

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section

theorem Auto.aux_squareRootGaussianDifference_integrable {a : ℤ → ℝ}
    (ha : SpacedSequence a) (j : ℤ) :
    Integrable (fun ξ : ℝ =>
      Real.sqrt (Auto.gaussian (a (j - 1) * ξ) -
        Auto.gaussian (a j * ξ))) := by sorry
