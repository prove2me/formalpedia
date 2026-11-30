-- Prove2me | Theorems.hex_91.hex_3e.Thm_Auto_aux_sMultiplier_differentiable
-- name    : Auto.aux_sMultiplier_differentiable
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T06:06:27.686563+00:00
-- url     : https://prove2.me/theorems/913ece67-6a0f-51a3-81bd-b5763062f1bb
-- title:
--   Auto: aux s Multiplier differentiable
-- statement:
--   The scalar multiplier is differentiable, by its diagonal-square-root representation.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L1003-L1014
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L1003-L1014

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

theorem Auto.aux_sMultiplier_differentiable {n : ℕ}
    (γ : GeometricParameters n) (i : Fin γ.k) (j : ℤ) :
    Differentiable ℝ (sMultiplier γ i j) := by sorry
