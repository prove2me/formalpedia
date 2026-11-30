-- Prove2me | Theorems.hex_4b.hex_71.Thm_SYK_CLT_Setting_relativeFluctuation_clt
-- name    : SYK.CLT.Setting.relativeFluctuation_clt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:35:39.048265+00:00
-- url     : https://prove2.me/theorems/4b717bec-09c5-5184-a052-75ad3254f6b4
-- title:
--   Setting: relative Fluctuation clt
-- statement:
--   The Setting construction uses the relative Fluctuation clt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Limit/EuclideanRelativeCLT.lean#L65-L82
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Limit/EuclideanRelativeCLT.lean#L65-L82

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

theorem SYK.CLT.Setting.relativeFluctuation_clt {q : ℕ} (S : Setting q)
    (hFE : AnnealedInput q S) :
    ∃ βq : ℝ, 0 < βq ∧ ∀ β : ℝ, |β| < βq → β ≠ 0 →
      TendstoInDistribution (S.relativeFluctuation β) atTop
        (fun x : ℝ => x)
        (fun n => standardGaussianMeasure (S.N n) q)
        (gaussianReal 0 (limitVariance q hFE.ℓ β)) := by sorry
