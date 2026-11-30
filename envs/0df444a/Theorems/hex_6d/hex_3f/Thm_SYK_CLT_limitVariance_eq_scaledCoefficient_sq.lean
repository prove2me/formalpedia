-- Prove2me | Theorems.hex_6d.hex_3f.Thm_SYK_CLT_limitVariance_eq_scaledCoefficient_sq
-- name    : SYK.CLT.limitVariance_eq_scaledCoefficient_sq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:35:44.247139+00:00
-- url     : https://prove2.me/theorems/6d3ff4da-6e43-5c9c-a4a0-39506c173209
-- title:
--   CLT: limit Variance eq scaled Coefficient sq
-- statement:
--   The CLT construction uses the limit Variance eq scaled Coefficient sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Limit/EuclideanRelativeCLT.lean#L45-L51
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Limit/EuclideanRelativeCLT.lean#L45-L51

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

theorem SYK.CLT.limitVariance_eq_scaledCoefficient_sq
    (q : ℕ) (ℓ : ℝ → ℝ) (β : ℝ) :
    (limitVariance q ℓ β : ℝ) =
      (β * deriv ℓ β * Real.sqrt ((q.factorial : ℝ) / 2)) ^ 2 := by sorry
