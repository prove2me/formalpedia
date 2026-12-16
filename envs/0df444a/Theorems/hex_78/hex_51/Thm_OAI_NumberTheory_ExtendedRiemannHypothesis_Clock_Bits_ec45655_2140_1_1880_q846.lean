-- Prove2me | Theorems.hex_78.hex_51.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Clock_Bits_ec45655_2140_1_1880_q846
-- name    : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.ec45655_2140_1_1880_q846
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-16T15:00:06.64233+00:00
-- url     : https://prove2.me/theorems/7851d4d2-b5b1-575e-9810-b3ac0b6c15fc
-- title:
--   OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.ec45655_2140_1_1880_q846: intermediate lemma from OpenAI, The extended Riemann hypothesis for Dedekind zeta functions
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction`, `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_artinLFunction` and `OAI.NumberTheory.ERH.extended_riemann_hypothesis`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *The extended Riemann hypothesis for Dedekind zeta functions*, OpenAI Math Release, December 11, 2026, result family 384, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.ec45655_2140_1_1880` of [lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Bits/Chunks.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Bits/Chunks.lean) at commit 0a7d702, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits`):
--
--   ```lean
--   theorem ec45655_2140_1_1880_q846 :
--       ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i) l → @LT.lt Real Real.instLT l (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i)) → ∀ (s : Real), @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.a p) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) s → @LE.le Real Real.instLE s (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.b p)) → ec45655_2140_1_11 ec45655_2140_1_81 (ec45655_2140_1_344 p s) → And (ec45655_2140_1_11 (ec45655_2140_1_147 l s) (ec45655_2140_1_626 p u i)) (ec45655_2140_1_11 ec45655_2140_1_81 (ec45655_2140_1_344 p s))
--   ```
--
--   **Definitions.** The statement is written with `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.a` and `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.b` (definitions bundle `OAIQ846ER000` of this split); `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.ec45655_2140_1_11`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.ec45655_2140_1_147` and `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.ec45655_2140_1_81` (definitions bundle `OAIQ846ER002` of this split); `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.ec45655_2140_1_344` and `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.ec45655_2140_1_626` (definitions bundle `OAIQ846ER010` of this split).
--
--   **Used by.** The proof of `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.exists_good_freq_q846` of this split imports it.
-- source:
--   OpenAI, The extended Riemann hypothesis for Dedekind zeta functions, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 384; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Bits/Chunks.lean (declaration OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.ec45655_2140_1_1880)

import Lean
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Base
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
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_0d.hex_d3.Def_OAIQ846ER010

section

attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits

variable (p : Params)

theorem ec45655_2140_1_1880_q846 :
    ∀ (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)), @LE.le Real Real.instLE (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i) l → @LT.lt Real Real.instLT l (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 16) (@instOfNatAtLeastTwo Real (nat_lit 16) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 15) (instOfNatNat (nat_lit 15))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 14) (instOfNatNat (nat_lit 14))))))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i)) → ∀ (s : Real), @LE.le Real Real.instLE (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.a p) (@OfNat.ofNat Real (nat_lit 4) (@instOfNatAtLeastTwo Real (nat_lit 4) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))))))) s → @LE.le Real Real.instLE s (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 8) (@instOfNatAtLeastTwo Real (nat_lit 8) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 6) (instOfNatNat (nat_lit 6))))))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.b p)) → ec45655_2140_1_11 ec45655_2140_1_81 (ec45655_2140_1_344 p s) → And (ec45655_2140_1_11 (ec45655_2140_1_147 l s) (ec45655_2140_1_626 p u i)) (ec45655_2140_1_11 ec45655_2140_1_81 (ec45655_2140_1_344 p s)) := by
  sorry

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits
end
end
end
