-- Prove2me | Theorems.hex_75.hex_cd.Thm_Auto_aux_caseOne_m1_sqrt_arg_le
-- name    : Auto.aux_caseOne_m1_sqrt_arg_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T08:04:13.921015+00:00
-- url     : https://prove2.me/theorems/75cd0185-f39d-5b24-a930-fae8c1eedb1e
-- title:
--   Auto: aux case One m1 sqrt arg le
-- statement:
--   In the orientation-one case the kernel sees `√2 * p`; this only improves
--   the real bracket profile.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L6157-L6172
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L6157-L6172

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

theorem Auto.aux_caseOne_m1_sqrt_arg_le (N t p : ℝ)
    (hN : 0 ≤ N) (ht : 0 < t) :
    scaledBracketBumpReal N t (Real.sqrt 2 * p) ≤
      scaledBracketBumpReal N t p := by sorry
