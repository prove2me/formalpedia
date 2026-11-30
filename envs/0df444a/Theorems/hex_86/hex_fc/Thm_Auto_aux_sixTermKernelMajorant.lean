-- Prove2me | Theorems.hex_86.hex_fc.Thm_Auto_aux_sixTermKernelMajorant
-- name    : Auto.aux_sixTermKernelMajorant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:38:29.943483+00:00
-- url     : https://prove2.me/theorems/86fcd949-d1f5-5240-ab62-91b69d8bab8c
-- title:
--   Auto: aux six Term Kernel Majorant
-- statement:
--   This auxiliary arithmetic step combines the tensor-product contribution and the two
--   Gaussian-difference contributions into the six-term kernel majorant.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L740-L751
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L740-L751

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

theorem Auto.aux_sixTermKernelMajorant {A c d S r₀ r₁ : ℝ}
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hS : 0 ≤ S) (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁)
    (hA : A ≤ 4 * c ^ 2 * S) :
    A + d ^ 2 * r₀ + d ^ 2 * r₁ ≤
      (4 * c ^ 2 + d ^ 2) * (S + r₀ + r₁) := by sorry
