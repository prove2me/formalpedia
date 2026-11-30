-- Prove2me | Theorems.hex_cf.hex_f9.Thm_Auto_aux_caseOne_M1_zero_rescale
-- name    : Auto.aux_caseOne_M1_zero_rescale
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:39:42.536363+00:00
-- url     : https://prove2.me/theorems/cff9ddb2-d635-4ee3-883c-6616c4980603
-- title:
--   Auto: aux case One M1 zero rescale
-- statement:
--   Exact rescaling of the orientation-one M₁ term coming from an orientation-zero
--   H occurrence.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L3707-L3736
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L3707-L3736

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

theorem Auto.aux_caseOne_M1_zero_rescale (w0 w1 lam t0 t1 : ℝ) :
    scaledBracketBumpReal (3 / 2 : ℝ) lam w0 *
        scaledBracketBumpReal (3 / 2 : ℝ) (max t0 t1) (2 * w1) =
      scaledBracketBumpReal (3 / 2 : ℝ) (Real.sqrt 2 * lam) (Real.sqrt 2 * w0) *
        scaledBracketBumpReal (3 / 2 : ℝ) ((max t0 t1) / Real.sqrt 2)
          (Real.sqrt 2 * w1) := by sorry
