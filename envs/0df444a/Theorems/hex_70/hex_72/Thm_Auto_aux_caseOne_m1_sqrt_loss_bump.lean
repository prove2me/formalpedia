-- Prove2me | Theorems.hex_70.hex_72.Thm_Auto_aux_caseOne_m1_sqrt_loss_bump
-- name    : Auto.aux_caseOne_m1_sqrt_loss_bump
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T13:14:24.474658+00:00
-- url     : https://prove2.me/theorems/7072deb1-6e72-5562-8c06-55c4ba64fc30
-- title:
--   Auto: aux case One m1 sqrt loss bump
-- statement:
--   Combines the loss based on `p` with the orientation-one H bump, whose first
--   coordinate is `√2 p`.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L6534-L6567
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L6534-L6567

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

theorem Auto.aux_caseOne_m1_sqrt_loss_bump (t p : ℝ) (ht : 0 < t) :
    Real.sqrt (1 + t⁻¹ * |p|) * scaledBracketBump 2 t (-Real.sqrt 2 * p) ≤
      scaledBracketBumpReal (3 / 2 : ℝ) t (Real.sqrt 2 * p) := by sorry
