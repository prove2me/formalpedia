-- Prove2me | Theorems.hex_a8.hex_44.Thm_Auto_aux_caseOne_meanFour_nonneg
-- name    : Auto.aux_caseOne_meanFour_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:13:58.698051+00:00
-- url     : https://prove2.me/theorems/a8442dad-de3c-53ff-9822-aa8c5007d7f2
-- title:
--   Auto: aux case One mean Four nonneg
-- statement:
--   The Auto construction uses the aux case One mean Four nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L7242-L7260
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L7242-L7260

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

theorem Auto.aux_caseOne_meanFour_nonneg :
    0 ≤ C_meanFourScaleGaussianKernel 2 := by sorry
