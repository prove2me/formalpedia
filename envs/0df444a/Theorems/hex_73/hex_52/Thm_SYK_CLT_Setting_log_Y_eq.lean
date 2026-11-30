-- Prove2me | Theorems.hex_73.hex_52.Thm_SYK_CLT_Setting_log_Y_eq
-- name    : SYK.CLT.Setting.log_Y_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:02:27.466621+00:00
-- url     : https://prove2.me/theorems/73523f25-6083-582b-851b-7b9290a8ff01
-- title:
--   Setting: log Y eq
-- statement:
--   The Setting construction uses the log Y eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Basic.lean#L219-L222
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Basic.lean#L219-L222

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

theorem SYK.CLT.Setting.log_Y_eq (β : ℝ) (n : ℕ) (g : CouplingSpace (S.N n) q) :
    Real.log (S.Y β n g) = Real.log (S.Z β n g) - Real.log (S.meanZ β n) := by sorry
