-- Prove2me | Theorems.hex_c2.hex_89.Thm_BernoulliLSI_bernoulli_logSobolev_app
-- name    : BernoulliLSI.bernoulli_logSobolev_app
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T12:18:26.599137+00:00
-- url     : https://prove2.me/theorems/c2899a4b-f7fe-562a-8845-cb92d30e7254
-- title:
--   Bernoulli LSI: bernoulli log Sobolev app
-- statement:
--   **Application of Bernoulli Log-Sobolev to Compactly Supported Smooth Functions**
--
--   For f ∈ C_c²(ℝ) (compactly supported, twice continuously differentiable), the entropy
--   of f² under the law of the Rademacher sum S_{n+1} is bounded by half the expected
--   sum of squared differences:
--
--     Ent_{S_{n+1}}(f²) ≤ (1/2) · ∑ᵢ E[(f(S_{n+1}) - f(S_{n+1} with coord i flipped))²]
--
--   This is the continuous-function version of the Bernoulli log-Sobolev inequality,
--   which serves as a key intermediate step toward the Gaussian log-Sobolev inequality
--   via the central limit theorem.
--
--   Source: https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/BernoulliLSI.lean#L1609-L1632
-- source:
--   https://github.com/YuanheZ/lean-stat-learning-theory/blob/d0f506f0a695018265dccb33bcb05e2f5ca1c876/SLT/GaussianLSI/BernoulliLSI.lean#L1609-L1632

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

theorem BernoulliLSI.bernoulli_logSobolev_app {f : ℝ → ℝ} (hf : CompactlySupportedSmooth f) (n : ℕ) :
    LogSobolev.entropy (rademacherLaw (n + 1)).toMeasure (fun x => (f x)^2) ≤
    (1/2) * ∑ i : Fin (n + 1), ∫ x,
        (f (rademacherSumProd (n + 1) x) - f (rademacherSumShifted (n + 1) i x))^2
          ∂rademacherProductMeasure (n + 1) := by sorry
