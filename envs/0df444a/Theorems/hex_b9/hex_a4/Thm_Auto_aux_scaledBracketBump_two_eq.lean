-- Prove2me | Theorems.hex_b9.hex_a4.Thm_Auto_aux_scaledBracketBump_two_eq
-- name    : Auto.aux_scaledBracketBump_two_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:24:51.933211+00:00
-- url     : https://prove2.me/theorems/b9a410bd-7985-45ed-bcac-c8c48e14b8b0
-- title:
--   Auto: aux scaled Bracket Bump two eq
-- statement:
--   This auxiliary identity writes the second-order scaled bracket bump in a form convenient for
--   comparing nearby scales.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L806-L814
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L806-L814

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

theorem Auto.aux_scaledBracketBump_two_eq {t x : ℝ} (ht : 0 < t) :
    scaledBracketBump 2 t x = t / (t + |x|) ^ 2 := by sorry
