-- Prove2me | Theorems.hex_5c.hex_40.Thm_SYK_CLT_standard_partition_and_log_partition_clt
-- name    : SYK.CLT.standard_partition_and_log_partition_clt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:39:39.775959+00:00
-- url     : https://prove2.me/theorems/5c40e482-dbb2-5419-897f-57ed7d57ce87
-- title:
--   CLT: standard partition and log partition clt
-- statement:
--   The three CLTs and variance positivity for the standard family,
--   under the explicit annealed proposition for that same family.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/StandardModel.lean#L75-L91
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/StandardModel.lean#L75-L91

module
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
public import Definitions.hex_5a.hex_b4.Def_SYK_Model_StandardRepresentation
public import Definitions.hex_29.hex_f0.Def_SYK_CLT_Main
public import Definitions.hex_d7.hex_2f.Def_SYK_CLT_Normalization
public import Mathlib.Analysis.Matrix.Normed
public import Definitions.hex_0b.hex_54.Def_SYK_CLT_StandardModel
set_option autoImplicit true
@[expose] public section
public section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal Matrix.Norms.Operator
open SYK SYK.CLT

theorem SYK.CLT.standard_partition_and_log_partition_clt {q : ℕ}
    (hq : Even q) (hq4 : 4 ≤ q)
    (hFE : AnnealedInput q (standardSetting q hq hq4)) :
    let S := standardSetting q hq hq4
    ∃ βq : ℝ, 0 < βq ∧
      ∀ β : ℝ, |β| < βq → β ≠ 0 →
        Tendsto (S.annealedFreeEnergy β) atTop (𝓝 (hFE.ℓ β)) ∧
        TendstoInDistribution (S.relativeFluctuation β) atTop (fun x : ℝ ↦ x)
          (fun n ↦ standardGaussianMeasure (S.N n) q)
          (gaussianReal 0 (limitVariance q hFE.ℓ β)) ∧
        TendstoInDistribution (S.logFluctuation β) atTop (fun x : ℝ ↦ x)
          (fun n ↦ standardGaussianMeasure (S.N n) q)
          (gaussianReal 0 (limitVariance q hFE.ℓ β)) ∧
        0 < limitVariance q hFE.ℓ β ∧ (∀ n, 0 < S.varianceZ β n) ∧
        TendstoInDistribution (S.standardizedFluctuation β) atTop (fun x : ℝ ↦ x)
          (fun n ↦ standardGaussianMeasure (S.N n) q) (gaussianReal 0 1) := by sorry
