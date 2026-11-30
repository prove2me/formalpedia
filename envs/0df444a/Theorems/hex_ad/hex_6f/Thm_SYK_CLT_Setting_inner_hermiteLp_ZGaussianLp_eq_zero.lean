-- Prove2me | Theorems.hex_ad.hex_6f.Thm_SYK_CLT_Setting_inner_hermiteLp_ZGaussianLp_eq_zero
-- name    : SYK.CLT.Setting.inner_hermiteLp_ZGaussianLp_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:09:24.271915+00:00
-- url     : https://prove2.me/theorems/ad6fd4b0-78f0-566e-b07c-58dbf363e201
-- title:
--   Setting: inner hermite Lp ZGaussian Lp eq zero
-- statement:
--   Every odd Hermite coefficient of `Setting.Z` vanishes in Gaussian `L²`.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/PartitionSymmetry.lean#L207-L225
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/PartitionSymmetry.lean#L207-L225

module
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
public import Definitions.hex_bc.hex_74.Def_SYK_CLT_Chaos_CliffordSignParity
public import Definitions.hex_02.hex_05.Def_SYK_Probability_GaussianChaos_Orthogonality
public import Definitions.hex_7b.hex_6f.Def_SYK_CLT_Chaos_PartitionSymmetry
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory
open scoped InnerProductSpace
open SYK.GaussianChaos
open SYK SYK.CLT

theorem SYK.CLT.Setting.inner_hermiteLp_ZGaussianLp_eq_zero {q : ℕ} (S : Setting q)
    (β : ℝ) (n : ℕ) (α : InteractionIndex (S.N n) q → ℕ)
    (hα : IsOddMultiIndex α) :
    ⟪hermiteLp α, S.ZGaussianLp β n⟫_ℝ = 0 := by sorry
