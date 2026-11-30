-- Prove2me | Theorems.hex_74.hex_14.Thm_Auto_aux_hKernelMaxScale_spaced
-- name    : Auto.aux_hKernelMaxScale_spaced
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T04:53:13.269384+00:00
-- url     : https://prove2.me/theorems/74147c85-9e37-5ee2-95c4-80806b9b308b
-- title:
--   Auto: aux h Kernel Max Scale spaced
-- statement:
--   This auxiliary theorem verifies that the pointwise maximum scales used when `u(i)=0`
--   remain multiplicatively spaced.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L1258-L1261
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L1258-L1261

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

theorem Auto.aux_hKernelMaxScale_spaced {n : ℕ} (γ : GeometricParameters n)
    (i : Fin γ.k) (m : Fin 2) : SpacedSequence (aux_hKernelMaxScale γ i m) := by sorry
