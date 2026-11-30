-- Prove2me | Theorems.hex_d6.hex_00.Thm_Auto_aux_gaussianDominationWeight_nonneg
-- name    : Auto.aux_gaussianDominationWeight_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:20:04.014138+00:00
-- url     : https://prove2.me/theorems/d600bd0d-83d7-512b-a7e9-79bb0cbb2294
-- title:
--   Auto: aux gaussian Domination Weight nonneg
-- statement:
--   This auxiliary positivity fact is used for the nonnegative Gaussian series in the combined
--   domination statement.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L609-L612
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L609-L612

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

theorem Auto.aux_gaussianDominationWeight_nonneg (m : Fin 2 → ℕ) :
    0 ≤ aux_gaussianDominationWeight m := by sorry
