-- Prove2me | Theorems.hex_4a.hex_66.Thm_OAI_NumberTheory_Beal_Pair_exclude_q852
-- name    : OAI.NumberTheory.Beal.Pair.exclude_q852
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-18T02:56:17.373828+00:00
-- url     : https://prove2.me/theorems/4a6682c0-61bc-5ce9-b65f-05465128f494
-- title:
--   OAI.NumberTheory.Beal.Pair.exclude_q852: intermediate lemma from OpenAI, Beal's conjecture and primes of order three (openai/math family 385)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `Beal_Conjecture`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Beal's conjecture and primes of order three (openai/math family 385)*, OpenAI Math Release, December 14, 2026, result family 385, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.NumberTheory.Beal.Pair.exclude` of [lean/OAI/NumberTheory/Beal/Pair.lean](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/Pair.lean) at commit d8a83e9, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.NumberTheory.Beal.Pair`, with `open Cyclic Ranges`):
--
--   ```lean
--   theorem exclude_q852 (rb : RationalBounds) (d6 : DegreeSix) (d12 : DegreeTwelve)
--       ⦃i j k : ℕ⦄ (hi : ReducedExponent i) (hj : ReducedExponent j) (hk : ReducedExponent k)
--       (ij : i ≤ j) (jk : j ≤ k) (h : i ≥ 4 ∨ j ≥ 5) : Exclude i j k
--   ```
--
--   **Definitions.** The statement is written with `OAI.NumberTheory.Beal.Cyclic.DegreeSix`, `OAI.NumberTheory.Beal.Cyclic.DegreeTwelve` and `OAI.NumberTheory.Beal.Cyclic.RationalBounds` (definitions bundle `OAIQ852BL001` of this split); `OAI.NumberTheory.Beal.ReducedExponent` (definitions bundle `OAIQ852BL003` of this split); `OAI.NumberTheory.Beal.Exclude` (definitions bundle `OAIQ852BL005` of this split).
--
--   **Used by.** The proof of `OAI.NumberTheory.Beal.conjecture_q852` of this split imports it.
-- source:
--   OpenAI, Beal's conjecture and primes of order three (openai/math family 385), OpenAI Math Release, December 14, 2026, https://github.com/openai/math (result family 385; paper: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/385.md; Apache License 2.0); Lean: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/Pair.lean (declaration OAI.NumberTheory.Beal.Pair.exclude)

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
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
import Mathlib.NumberTheory.FLT.Four
import Mathlib.NumberTheory.NumberField.Cyclotomic.PID
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_6a.hex_1f.Def_OAIQ852BL003
import Definitions.hex_6f.hex_74.Def_OAIQ852BL005

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Pair
open Cyclic Ranges

variable {i j k x y z : ℕ}

theorem exclude_q852 (rb : RationalBounds) (d6 : DegreeSix) (d12 : DegreeTwelve)
    ⦃i j k : ℕ⦄ (hi : ReducedExponent i) (hj : ReducedExponent j) (hk : ReducedExponent k)
    (ij : i ≤ j) (jk : j ≤ k) (h : i ≥ 4 ∨ j ≥ 5) : Exclude i j k := by
  sorry

end OAI.NumberTheory.Beal.Pair
end
