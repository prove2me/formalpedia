-- Prove2me | Theorems.hex_cd.hex_66.Thm_SYK_CLT_partition_clt
-- name    : SYK.CLT.partition_clt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:37:32.797136+00:00
-- url     : https://prove2.me/theorems/cd66f529-612b-598b-8fb2-826406da539f
-- title:
--   CLT: partition clt
-- statement:
--   The partition-function part of `thm:partition-clt` at nonzero inverse temperature.
--   The joint theorem below additionally supplies the logarithmic CLT.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Main.lean#L29-L49
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Main.lean#L29-L49

module
public import Definitions.hex_a2.hex_16.Def_SYK_CLT_Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Analysis.Matrix.Normed
public import Definitions.hex_45.hex_89.Def_SYK_CLT_Limit_EuclideanRelativeCLT
public import Definitions.hex_d2.hex_2f.Def_SYK_CLT_Limit_FiniteVariancePositivity
public import Definitions.hex_4b.hex_cf.Def_SYK_CLT_Limit_StandardizedCLT
public import Definitions.hex_d6.hex_c4.Def_SYK_CLT_Log_Asymptotics
public import Definitions.hex_29.hex_f0.Def_SYK_CLT_Main
set_option autoImplicit true
@[expose] public section
public section
open Filter MeasureTheory ProbabilityTheory
open scoped Topology NNReal
open scoped Matrix.Norms.Operator
open SYK SYK.CLT

theorem SYK.CLT.partition_clt {q : ℕ}
    (S : Setting q) (hFE : AnnealedInput q S) :
    ∃ βq : ℝ, 0 < βq ∧
      ∀ β : ℝ, |β| < βq → β ≠ 0 →
        Tendsto (S.annealedFreeEnergy β) atTop (𝓝 (hFE.ℓ β)) ∧
        TendstoInDistribution (S.relativeFluctuation β) atTop (fun x : ℝ ↦ x)
          (fun n ↦ standardGaussianMeasure (S.N n) q)
          (gaussianReal 0 (limitVariance q hFE.ℓ β)) ∧
        0 < limitVariance q hFE.ℓ β ∧ (∀ n, 0 < S.varianceZ β n) ∧
        TendstoInDistribution (S.standardizedFluctuation β) atTop (fun x : ℝ ↦ x)
          (fun n ↦ standardGaussianMeasure (S.N n) q) (gaussianReal 0 1) := by sorry
