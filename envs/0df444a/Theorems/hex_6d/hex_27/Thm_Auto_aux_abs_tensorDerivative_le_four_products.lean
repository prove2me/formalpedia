-- Prove2me | Theorems.hex_6d.hex_27.Thm_Auto_aux_abs_tensorDerivative_le_four_products
-- name    : Auto.aux_abs_tensorDerivative_le_four_products
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:37:47.365358+00:00
-- url     : https://prove2.me/theorems/6d274ea8-452c-5ee4-bb69-295d4c4c4337
-- title:
--   Auto: aux abs tensor Derivative le four products
-- statement:
--   This auxiliary product-rule majorant is the algebraic part of the derivative kernel
--   estimate.  It keeps the inverse scale attached to the factor on which the derivative falls.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L657-L706
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L657-L706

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

theorem Auto.aux_abs_tensorDerivative_le_four_products
    {f₀ f₁ d₀ d₁ c d a₀ a₁ b₀ b₁ u₀ u₁ v₀ v₁ : ℝ}
    (hc : 0 ≤ c) (hd : 0 ≤ d) (ha₀ : 0 ≤ a₀) (ha₁ : 0 ≤ a₁)
    (hb₀ : 0 ≤ b₀) (hb₁ : 0 ≤ b₁) (hu₀ : 0 ≤ u₀) (hu₁ : 0 ≤ u₁)
    (hv₀ : 0 ≤ v₀) (hv₁ : 0 ≤ v₁)
    (hf₀ : |f₀| ≤ 2 * c * (u₀ + u₁))
    (hf₁ : |f₁| ≤ 2 * c * (v₀ + v₁))
    (hd₀ : |d₀| ≤ d * (a₀ * u₀ + a₁ * u₁))
    (hd₁ : |d₁| ≤ d * (b₀ * v₀ + b₁ * v₁)) :
    |d₀ * f₁ + f₀ * d₁| ≤ 4 * c * d *
      ((a₀ + b₀) * u₀ * v₀ + (a₀ + b₁) * u₀ * v₁ +
        (a₁ + b₀) * u₁ * v₀ + (a₁ + b₁) * u₁ * v₁) := by sorry
