-- Prove2me | Theorems.hex_91.hex_98.Thm_Auto_aux_GaussianDominationConclusion_mono
-- name    : Auto.aux_GaussianDominationConclusion_mono
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T12:32:50.494137+00:00
-- url     : https://prove2.me/theorems/9198e5ae-d422-51e8-88e5-5736d45ffd64
-- title:
--   Auto: aux Gaussian Domination Conclusion mono
-- statement:
--   A Gaussian-domination witness remains valid after increasing its majorant constant.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L2715-L2763
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L2715-L2763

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

theorem Auto.aux_GaussianDominationConclusion_mono {n : ℕ}
    (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1) (i : Fin γ.k)
    (ι : MultiplierIndex γ) {C C' : ℝ} (hCC' : C ≤ C') :
    aux_GaussianDominationConclusion γ hkn i ι C →
      aux_GaussianDominationConclusion γ hkn i ι C' := by sorry
