-- Prove2me | Theorems.hex_c4.hex_dd.Thm_Auto_aux_gaussianRescale_nonneg
-- name    : Auto.aux_gaussianRescale_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:25:29.535518+00:00
-- url     : https://prove2.me/theorems/c4dde373-c6ef-5d69-994e-82795c4f0ac4
-- title:
--   Auto: aux gaussian Rescale nonneg
-- statement:
--   This auxiliary positivity fact removes the junk-value branch of a rescaled Gaussian at
--   the positive scales supplied by spaced sequences.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L493-L496
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L493-L496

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

theorem Auto.aux_gaussianRescale_nonneg {t : ℝ} (ht : 0 < t) (x : ℝ) :
    0 ≤ gaussianRescale t x := by sorry
