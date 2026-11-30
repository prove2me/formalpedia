-- Prove2me | Theorems.hex_8b.hex_6c.Thm_Auto_aux_caseTwo_ScratchCase2Fourier_primitive_integration_by_parts_of_bounds
-- name    : Auto.aux_caseTwo.ScratchCase2Fourier.primitive_integration_by_parts_of_bounds
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:21:54.123419+00:00
-- url     : https://prove2.me/theorems/8b6c5334-e6a4-5fb8-b230-dec00d53ff1a
-- title:
--   Scratch Case2 Fourier: primitive integration by parts of bounds
-- statement:
--   The Scratch Case2 Fourier construction uses the primitive integration by parts of bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L8145-L8178
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L8145-L8178

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseTwo
open Auto.aux_caseTwo.ScratchCase2Fourier

theorem Auto.aux_caseTwo.ScratchCase2Fourier.primitive_integration_by_parts_of_bounds (rho g : ℝ → ℝ)
    (hrho : Continuous rho) (hg : ∀ x : ℝ, DifferentiableAt ℝ g x)
    (hgint : Integrable g) (C_rho C_R : ℝ)
    (hrhoBound : ∀ x : ℝ, |rho x| ≤ C_rho)
    (hRBound : ∀ x : ℝ, |∫ q : ℝ in (0 : ℝ)..x, rho q| ≤ C_R)
    (hprimitiveDeriv : Integrable (fun x : ℝ =>
      (∫ q : ℝ in (0 : ℝ)..x, rho q) * fderiv ℝ g x 1)) :
    (∫ x : ℝ, rho x * g x) =
      -∫ x : ℝ, (∫ q : ℝ in (0 : ℝ)..x, rho q) * fderiv ℝ g x 1 := by sorry
