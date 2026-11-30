-- Prove2me | Theorems.hex_a9.hex_a6.Thm_BernoulliLSI_entropy_bernoulli_eq_rademacher
-- name    : BernoulliLSI.entropy_bernoulli_eq_rademacher
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:18:19.937953+00:00
-- url     : https://prove2.me/theorems/a9a6846e-4664-5a1f-ad77-576d25d6ed24
-- title:
--   Bernoulli LSI: entropy bernoulli eq rademacher
-- statement:
--   Key lemma: Entropy is preserved under the measure isomorphism.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/BernoulliLSI.lean#L1507-L1525
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/BernoulliLSI.lean#L1507-L1525

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Logic.Function.Basic
import Definitions.hex_04.hex_f7.Def_SLT_GaussianLSI_Entropy
import Definitions.hex_b1.hex_ea.Def_SLT_GaussianLSI_TwoPoint
import Definitions.hex_42.hex_db.Def_SLT_GaussianPoincare_Limit
import Definitions.hex_4c.hex_ff.Def_SLT_GaussianLSI_BernoulliLSI
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real Set Filter Function
open scoped ENNReal NNReal BigOperators Topology
noncomputable section
open BernoulliLSI
variable {n : ℕ}
open EfronSteinApp GaussianPoincare

theorem BernoulliLSI.entropy_bernoulli_eq_rademacher {n : ℕ} [NeZero n]
    {g : RademacherSpace n → ℝ} (hg : Continuous g) :
    LogSobolev.entropy (bernoulliUniform n) (fun ε => (g (toRademacher ε))^2) =
    LogSobolev.entropy (rademacherProductMeasure n) (fun x => (g x)^2) := by sorry
