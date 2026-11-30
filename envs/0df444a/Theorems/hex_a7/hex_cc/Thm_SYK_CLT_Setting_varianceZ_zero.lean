-- Prove2me | Theorems.hex_a7.hex_cc.Thm_SYK_CLT_Setting_varianceZ_zero
-- name    : SYK.CLT.Setting.varianceZ_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:02:16.27666+00:00
-- url     : https://prove2.me/theorems/a7cc600f-9314-57b5-bf0d-92b79fb511b9
-- title:
--   Setting: variance Z zero
-- statement:
--   At `β = 0`, the partition function is constant and its disorder variance
--   is zero. Thus its standardized fluctuation is not a standard normal.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Basic.lean#L130-L142
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Basic.lean#L130-L142

module
public import Definitions.hex_b6.hex_b1.Def_SYK_CLT_FiniteModel
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.Normed
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
set_option autoImplicit true
@[expose] public section
public section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal
open scoped Matrix.Norms.Operator
open SYK SYK.CLT
attribute [instance] Setting.fintype Setting.decidableEq Setting.nonempty
open SYK.CLT.Setting
variable {q : ℕ} (S : Setting q)

theorem SYK.CLT.Setting.varianceZ_zero (n : ℕ) : S.varianceZ 0 n = 0 := by sorry
