-- Prove2me | Theorems.hex_d8.hex_28.Thm_OAI_NumberTheory_Transcendence_Exponential_ME_ec60404_4710_1_9617_q847
-- name    : OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_9617_q847
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T22:16:28.321069+00:00
-- url     : https://prove2.me/theorems/d8284d12-48dd-5812-a60c-cc374375db42
-- title:
--   OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_9617_q847: intermediate lemma from OpenAI, Curve-period approximation and subspace results (openai/math family 382, Lean-only)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.NumberTheory.Transcendence.CurvePeriods.irrationality_exponent`, `OAI.NumberTheory.Transcendence.CurvePeriods.polynomial_approximation`, `OAI.NumberTheory.Transcendence.CurvePeriods.simultaneous_approximation`, `OAI.NumberTheory.Transcendence.CurvePeriods.projective_subspace`, `OAI.NumberTheory.Transcendence.CurvePeriods.integer_subspace`, `OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.polynomial_approximation` and `OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.simultaneous_approximation`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Curve-period approximation and subspace results (openai/math family 382, Lean-only)*, OpenAI Math Release, December 12, 2026, result family 382, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_9617` of [lean/OAI/NumberTheory/Transcendence/Exponential/ME/Estimates.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Exponential/ME/Estimates.lean) at commit 0a7d702, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.NumberTheory.Transcendence.Exponential.ME`, with `open Filter Param`):
--
--   ```lean
--   theorem ec60404_4710_1_9617_q847 :
--       ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → ∀ (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (T tiny : Real), ec60404_4710_1_21 ec60404_4710_1_232 T → ec60404_4710_1_21 T (Real.exp (ec60404_4710_1_440 (ec60404_4710_1_111 (OAI.NumberTheory.Transcendence.Exponential.ME.Param.k (ec60404_4710_1_73 z m))) (ec60404_4710_1_111 (ec60404_4710_1_94 (ec60404_4710_1_73 z m))))) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) tiny → ec60404_4710_1_21 tiny (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_4710_1_73 z m)) → @LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec60404_4710_1_5372 z m) (ec60404_4710_1_5329 z m) → @LT.lt Real (@Preorder.toLT Real Real.instPreorder) (ec60404_4710_1_5975 j D R z m T tiny) (ec60404_4710_1_5329 z m)
--   ```
--
--   **Definitions.** The statement is written with `OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal` and `OAI.NumberTheory.Transcendence.Exponential.ME.Param.k` (definitions bundle `OAIQ847CP002` of this split); `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_111`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_21`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_232`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_440`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_73` and `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_94` (definitions bundle `OAIQ847CP003` of this split); `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_198`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_4721`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_5153`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_5329`, `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_5372` and `OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_5975` (definitions bundle `OAIQ847CP008` of this split).
--
--   **Used by.** The proof of `OAI.NumberTheory.Transcendence.CurvePeriods.Approx.PiTranscendental.assembled_q847` of this split imports it.
-- source:
--   OpenAI, Curve-period approximation and subspace results (openai/math family 382, Lean-only), OpenAI Math Release, December 12, 2026, https://github.com/openai/math (result family 382; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md; Apache License 2.0); Lean: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Exponential/ME/Estimates.lean (declaration OAI.NumberTheory.Transcendence.Exponential.ME.ec60404_4710_1_9617)

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Algebra.Polynomial.SumIteratedDerivative
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Transcendental.Lindemann.AnalyticalPart
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Curry
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_76.hex_5c.Def_OAIQ847CP008

section

attribute [-instance] _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.Transcendence.Exponential.ME

open Filter Param

theorem ec60404_4710_1_9617_q847 :
    ∀ (j D : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) j → @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) D → ∀ (R : Real), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) R → ∀ (z : Nat), ec60404_4710_1_198 (ec60404_4710_1_4721 j D R) z → ∀ (m : Nat), ec60404_4710_1_198 (ec60404_4710_1_5153 j D R z) m → ∀ (T tiny : Real), ec60404_4710_1_21 ec60404_4710_1_232 T → ec60404_4710_1_21 T (Real.exp (ec60404_4710_1_440 (ec60404_4710_1_111 (OAI.NumberTheory.Transcendence.Exponential.ME.Param.k (ec60404_4710_1_73 z m))) (ec60404_4710_1_111 (ec60404_4710_1_94 (ec60404_4710_1_73 z m))))) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) tiny → ec60404_4710_1_21 tiny (OAI.NumberTheory.Transcendence.Exponential.ME.Param.goal (ec60404_4710_1_73 z m)) → @LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec60404_4710_1_5372 z m) (ec60404_4710_1_5329 z m) → @LT.lt Real (@Preorder.toLT Real Real.instPreorder) (ec60404_4710_1_5975 j D R z m T tiny) (ec60404_4710_1_5329 z m) := by
  sorry

end OAI.NumberTheory.Transcendence.Exponential.ME
end
