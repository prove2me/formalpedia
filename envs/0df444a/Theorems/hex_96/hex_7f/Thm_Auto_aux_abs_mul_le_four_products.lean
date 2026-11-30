-- Prove2me | Theorems.hex_96.hex_7f.Thm_Auto_aux_abs_mul_le_four_products
-- name    : Auto.aux_abs_mul_le_four_products
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:35:38.423857+00:00
-- url     : https://prove2.me/theorems/967ff002-475f-5ad8-971d-821cd73ff879
-- title:
--   Auto: aux abs mul le four products
-- statement:
--   This auxiliary algebraic estimate expands the product of the two two-scale bounds used
--   for the tensor-product term of the `H` multiplier.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L640-L651
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/MainArgument/GaussianDomination.lean#L640-L651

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

theorem Auto.aux_abs_mul_le_four_products {f g A u₀ u₁ v₀ v₁ : ℝ}
    (hA : 0 ≤ A) (hu₀ : 0 ≤ u₀) (hu₁ : 0 ≤ u₁)
    (hv₀ : 0 ≤ v₀) (hv₁ : 0 ≤ v₁)
    (hf : |f| ≤ A * (u₀ + u₁)) (hg : |g| ≤ A * (v₀ + v₁)) :
    |f * g| ≤ A ^ 2 * (u₀ * v₀ + u₀ * v₁ + u₁ * v₀ + u₁ * v₁) := by sorry
