-- Prove2me | Theorems.hex_a2.hex_7b.Thm_SYK_Probability_varying_l1_perturb_clt
-- name    : SYK.Probability.varying_l1_perturb_clt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:03:02.74646+00:00
-- url     : https://prove2.me/theorems/a27b8f1d-d9b0-5db6-9d19-6d888c680843
-- title:
--   Probability: varying l1 perturb clt
-- statement:
--   The Probability construction uses the varying l1 perturb clt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/LpDistributionTransfer.lean#L19-L82
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/LpDistributionTransfer.lean#L19-L82

module
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Definitions.hex_14.hex_82.Def_SYK_Probability_LpDistributionTransfer
set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
open SYK SYK.Probability

theorem SYK.Probability.varying_l1_perturb_clt
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μs : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μs n)]
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (X Y : (n : ℕ) → Ω n → ℝ) (Z : ℝ → ℝ)
    (hX : TendstoInDistribution X atTop Z μs ν)
    (hY : ∀ n, AEMeasurable (Y n) (μs n))
    (hErrInt : ∀ n, Integrable (fun ω => Y n ω - X n ω) (μs n))
    (hErr : Tendsto (fun n => ∫ ω, ‖Y n ω - X n ω‖ ∂μs n)
      atTop (𝓝 0)) :
    TendstoInDistribution Y atTop Z μs ν := by sorry
