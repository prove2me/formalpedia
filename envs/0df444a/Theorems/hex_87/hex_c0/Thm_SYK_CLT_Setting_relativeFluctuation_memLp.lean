-- Prove2me | Theorems.hex_87.hex_c0.Thm_SYK_CLT_Setting_relativeFluctuation_memLp
-- name    : SYK.CLT.Setting.relativeFluctuation_memLp
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:35:44.28214+00:00
-- url     : https://prove2.me/theorems/87c0a0cf-f906-5e78-a714-9c9b292723cb
-- title:
--   Setting: relative Fluctuation mem Lp
-- statement:
--   The Setting construction uses the relative Fluctuation mem Lp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Limit/EuclideanRelativeCLT.lean#L23-L28
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Limit/EuclideanRelativeCLT.lean#L23-L28

module
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
public import Definitions.hex_5b.hex_1d.Def_SYK_CLT_Limit_RelativeCLT
public import Definitions.hex_45.hex_89.Def_SYK_CLT_Limit_EuclideanRelativeCLT
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open SYK.GaussianChaos
open SYK SYK.CLT

theorem SYK.CLT.Setting.relativeFluctuation_memLp {q : ℕ} (S : Setting q)
    (β : ℝ) (n : ℕ) :
    MemLp (S.relativeFluctuation β n) 2
      (standardGaussianMeasure (S.N n) q) := by sorry
