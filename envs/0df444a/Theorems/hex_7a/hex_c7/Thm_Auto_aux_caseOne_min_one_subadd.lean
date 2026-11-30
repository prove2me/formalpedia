-- Prove2me | Theorems.hex_7a.hex_c7.Thm_Auto_aux_caseOne_min_one_subadd
-- name    : Auto.aux_caseOne_min_one_subadd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:44:23.219124+00:00
-- url     : https://prove2.me/theorems/7ac76279-9dc9-54c9-8fb8-76ea4957ffee
-- title:
--   Auto: aux case One min one subadd
-- statement:
--   Subadditivity of the clipped linear factor used to split the cancellation gain
--   between the two orientation-zero H coordinates.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L4166-L4183
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L4166-L4183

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

theorem Auto.aux_caseOne_min_one_subadd (a b : ℝ) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) :
    min 1 (a + b) ≤ min 1 a + min 1 b := by sorry
