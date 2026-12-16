-- Prove2me | Theorems.hex_da.hex_db.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_DigitSum_ec81416_4995_1_4085_q846
-- name    : OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_4085_q846
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-16T16:18:13.148477+00:00
-- url     : https://prove2.me/theorems/dadb768f-e4c6-5e99-ac54-7c74df201fd0
-- title:
--   OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_4085_q846: intermediate lemma from OpenAI, The extended Riemann hypothesis for Dedekind zeta functions
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction`, `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_artinLFunction` and `OAI.NumberTheory.ERH.extended_riemann_hypothesis`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *The extended Riemann hypothesis for Dedekind zeta functions*, OpenAI Math Release, December 11, 2026, result family 384, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_4085` of [lean/OAI/NumberTheory/ExtendedRiemannHypothesis/DigitSum/Estimates.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/DigitSum/Estimates.lean) at commit 0a7d702, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum`, with `open Primes Real Filter`):
--
--   ```lean
--   theorem ec81416_4995_1_4085_q846 :
--       ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → Not (ec81416_4995_1_13 (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2316 c i k)) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec81416_4995_1_2278 i) (ec81416_4995_1_3804 D i k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2876 D c i k) (Nat.add ec81416_4995_1_2132 ec81416_4995_1_2174) (Bool.or Bool.true Bool.true)
--   ```
--
--   **Definitions.** The statement is written with `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_153`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_2278`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_2316`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_2399`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_62`, `OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt` and `OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At` (definitions bundle `OAIQ846ER001` of this split); `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_13` (definitions bundle `OAIQ846ER002` of this split); `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass` (definitions bundle `OAIQ846ER003` of this split); `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_2876` (definitions bundle `OAIQ846ER006` of this split); `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_3804` (definitions bundle `OAIQ846ER012` of this split); `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_2132` and `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_2174` (definitions bundle `OAIQ846ER032` of this split); `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_2107` (definitions bundle `OAIQ846ER046` of this split).
--
--   **Used by.** The proof of `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.high_polylog_q846` of this split imports it.
-- source:
--   OpenAI, The extended Riemann hypothesis for Dedekind zeta functions, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 384; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/DigitSum/Estimates.lean (declaration OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_4085)

import Lean
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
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
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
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
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_c5.hex_e8.Def_OAIQ846ER032

section

attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum

open Primes Real Filter

variable {sa : ScaleParams}

variable {K : Type} [Field K] [NumberField K]
variable (Q : DigitPrime K)

theorem ec81416_4995_1_4085_q846 :
    ∀ (D : Nat) (c : Real), @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) c → ∀ (i : Nat), @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.At Nat ec81416_4995_1_62 (ec81416_4995_1_2107 D c) i → ∀ (k : Real), ec81416_4995_1_13 ec81416_4995_1_153 k → Not (ec81416_4995_1_13 (ec81416_4995_1_2399 D i k) (ec81416_4995_1_2316 c i k)) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec81416_4995_1_2278 i) (ec81416_4995_1_3804 D i k) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec81416_4995_1_2876 D c i k) (Nat.add ec81416_4995_1_2132 ec81416_4995_1_2174) (Bool.or Bool.true Bool.true) := by
  sorry

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
end
end
