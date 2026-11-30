-- Prove2me | Theorems.hex_5e.hex_f7.Thm_Auto_aux_realInverseFourier_eq_cosineIntegral
-- name    : Auto.aux_realInverseFourier_eq_cosineIntegral
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:10:45.807137+00:00
-- url     : https://prove2.me/theorems/5ef7ba08-8e86-50e6-884a-5581983e4c18
-- title:
--   Auto: aux real Inverse Fourier eq cosine Integral
-- statement:
--   This auxiliary Fourier identity turns the real part of the inverse Fourier transform of a
--   real-valued integrable function into the cosine integral used by
--   `squareRootGaussianDifference`.  It bridges the manuscript's two equivalent notations.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L45-L79
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/MultipliersHLN.lean#L45-L79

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

theorem Auto.aux_realInverseFourier_eq_cosineIntegral {f : ℝ → ℝ} (hf : Integrable f) (x : ℝ) :
    (FourierTransformInv.fourierInv (fun ξ : ℝ => (f ξ : ℂ)) x).re =
      ∫ ξ : ℝ, f ξ * Real.cos (2 * Real.pi * x * ξ) := by sorry
