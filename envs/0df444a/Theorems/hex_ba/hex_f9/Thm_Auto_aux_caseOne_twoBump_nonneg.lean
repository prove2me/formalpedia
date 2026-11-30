-- Prove2me | Theorems.hex_ba.hex_f9.Thm_Auto_aux_caseOne_twoBump_nonneg
-- name    : Auto.aux_caseOne_twoBump_nonneg
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:06:49.294131+00:00
-- url     : https://prove2.me/theorems/baf94580-92fd-5530-b798-592cb9fd055b
-- title:
--   Auto: aux case One two Bump nonneg
-- statement:
--   The Auto construction uses the aux case One two Bump nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L7262-L7265
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L7262-L7265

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

theorem Auto.aux_caseOne_twoBump_nonneg :
    0 ≤ C_twoBumpEstimate (3 / 2) (3 / 2) := by sorry
