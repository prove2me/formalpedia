-- Prove2me | Theorems.hex_7d.hex_aa.Thm_SYK_CLT_Setting_Y_firstChaos_eq_zero
-- name    : SYK.CLT.Setting.Y_firstChaos_eq_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:10:56.960514+00:00
-- url     : https://prove2.me/theorems/7daa0f1b-c08a-53c9-94f4-aaf5e5f94784
-- title:
--   Setting: Y first Chaos eq zero
-- statement:
--   The first Gaussian chaos of `Y_N` vanishes exactly.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/PartitionSymmetry.lean#L331-L341
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/PartitionSymmetry.lean#L331-L341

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

theorem SYK.CLT.Setting.Y_firstChaos_eq_zero {q : ℕ} (S : Setting q)
    (β : ℝ) (n : ℕ) :
    hermiteDegreeProjection 1 (S.YGaussianLp β n) = 0 := by sorry
