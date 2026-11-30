-- Prove2me | Theorems.hex_c2.hex_16.Thm_Auto_aux_caseTwo_ScratchCase2Fourier_hMultiplier_diagonal_differentiable
-- name    : Auto.aux_caseTwo.ScratchCase2Fourier.hMultiplier_diagonal_differentiable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:07:43.218136+00:00
-- url     : https://prove2.me/theorems/c2162a9c-f3f8-57cd-bda2-636dddcb0f4c
-- title:
--   Scratch Case2 Fourier: h Multiplier diagonal differentiable
-- statement:
--   The Scratch Case2 Fourier construction uses the h Multiplier diagonal differentiable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L8309-L8331
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L8309-L8331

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

theorem Auto.aux_caseTwo.ScratchCase2Fourier.hMultiplier_diagonal_differentiable {n : ℕ} (gamma : GeometricParameters n)
    (i : Fin gamma.k) (j : ℤ) (v : ℝ × ℝ) :
    DifferentiableAt ℝ
      (fun t : ℝ => hMultiplier gamma i j (v.1 + t, v.2 + t)) 0 := by sorry
