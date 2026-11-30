-- Prove2me | Theorems.hex_93.hex_6a.Thm_Auto_aux_inv_mul_scaledBracketBump_two_le_of_le_scale
-- name    : Auto.aux_inv_mul_scaledBracketBump_two_le_of_le_scale
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:42:42.133849+00:00
-- url     : https://prove2.me/theorems/936a82f5-6163-511c-91d0-1be3108e2d89
-- title:
--   Auto: aux inv mul scaled Bracket Bump two le of le scale
-- statement:
--   This auxiliary comparison is the derivative-scale version of the preceding bump comparison:
--   the extra inverse scale removes the loss incurred by enlarging a scale.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L820-L842
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L820-L842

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

theorem Auto.aux_inv_mul_scaledBracketBump_two_le_of_le_scale {t s x : ℝ}
    (ht : 0 < t) (hts : t ≤ s) :
    s⁻¹ * scaledBracketBump 2 s x ≤ t⁻¹ * scaledBracketBump 2 t x := by sorry
