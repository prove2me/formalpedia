-- Prove2me | Theorems.hex_9d.hex_d1.Thm_Auto_aux_sixTermDerivativeMajorant
-- name    : Auto.aux_sixTermDerivativeMajorant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:40:43.044639+00:00
-- url     : https://prove2.me/theorems/9dd1db25-a38c-55ae-865a-ee9417a83d12
-- title:
--   Auto: aux six Term Derivative Majorant
-- statement:
--   This auxiliary arithmetic step combines the tensor derivative contribution and the two
--   Gaussian derivative contributions into the six-term differentiated-kernel majorant.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L757-L770
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L757-L770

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

theorem Auto.aux_sixTermDerivativeMajorant {X c d g S r₀ r₁ : ℝ}
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hg : 0 ≤ g)
    (hS : 0 ≤ S) (hr₀ : 0 ≤ r₀) (hr₁ : 0 ≤ r₁)
    (hX : X ≤ 4 * c * d * S) :
    X + g * r₀ + g * r₁ ≤ (4 * c * d + g) * (S + r₀ + r₁) := by sorry
