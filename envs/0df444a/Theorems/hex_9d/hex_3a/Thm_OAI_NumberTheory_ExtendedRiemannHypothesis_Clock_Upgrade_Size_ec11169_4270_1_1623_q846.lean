-- Prove2me | Theorems.hex_9d.hex_3a.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Clock_Upgrade_Size_ec11169_4270_1_1623_q846
-- name    : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4270_1_1623_q846
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-16T15:51:37.258105+00:00
-- url     : https://prove2.me/theorems/9d3a4d54-e5e2-5cca-b7d8-0bc980bfd134
-- title:
--   OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4270_1_1623_q846: intermediate lemma from OpenAI, The extended Riemann hypothesis for Dedekind zeta functions
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction`, `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_artinLFunction` and `OAI.NumberTheory.ERH.extended_riemann_hypothesis`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *The extended Riemann hypothesis for Dedekind zeta functions*, OpenAI Math Release, December 11, 2026, result family 384, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4270_1_1623` of [lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Upgrade/Sizing.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Upgrade/Sizing.lean) at commit 0a7d702, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size`, with `open NumberField Primes Real`):
--
--   ```lean
--   theorem ec11169_4270_1_1623_q846 :
--       ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (d : @OAI.NumberTheory.ExtendedRiemannHypothesis.Digit (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa s) (nw nb : Nat), @LE.le Nat instLENat nb (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.B K ec_h0 ec_h1 sa Q s C sz) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) → Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec11169_4270_1_830 K ec_h0 ec_h1 sa Q s C sz nw nb) (ec11169_4270_1_473 K ec_h0 ec_h1 sa Q s d)) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec11169_4270_1_331 K ec_h0 ec_h1 sa Q s d) (ec11169_4270_1_524 K ec_h0 ec_h1 sa Q s C sz) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec11169_4270_1_524 K ec_h0 ec_h1 sa Q s C sz)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 2) (ec11169_4270_1_74 nw))
--   ```
--
--   **Definitions.** The statement is written with `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale` and `OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams` (definitions bundle `OAIQ846ER000` of this split); `OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt` (definitions bundle `OAIQ846ER001` of this split); `OAI.NumberTheory.ExtendedRiemannHypothesis.Digit` and `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size` (definitions bundle `OAIQ846ER005` of this split); `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4270_1_74` (definitions bundle `OAIQ846ER006` of this split); `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount` (definitions bundle `OAIQ846ER008` of this split); `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4270_1_331` (definitions bundle `OAIQ846ER013` of this split); `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4270_1_473`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4270_1_524` and `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4270_1_830` (definitions bundle `OAIQ846ER025` of this split).
--
--   **Used by.** The proof of `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.digit_q846` of this split imports it.
-- source:
--   OpenAI, The extended Riemann hypothesis for Dedekind zeta functions, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 384; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Upgrade/Sizing.lean (declaration OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4270_1_1623)

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.TransferInstance
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.Padics.Complex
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
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.Tactic.DeriveFintype
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_91.hex_c6.Def_OAIQ846ER025

section

attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade

open NumberField Primes Real

variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}

namespace Size

variable {Q : DigitPrime K} {s : Scale Q.q sa} {C : ℕ} (sz : Size Q s C)

section

variable {M : ℝ} (lo : 1000 * (Q.q : ℝ) ≤ M) (hi : M ≤ (s.m : ℝ) ^ C)

theorem ec11169_4270_1_1623_q846 :
    ∀ (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) (d : @OAI.NumberTheory.ExtendedRiemannHypothesis.Digit (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa s) (nw nb : Nat), @LE.le Nat instLENat nb (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.B K ec_h0 ec_h1 sa Q s C sz) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))) → Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec11169_4270_1_830 K ec_h0 ec_h1 sa Q s C sz nw nb) (ec11169_4270_1_473 K ec_h0 ec_h1 sa Q s d)) → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt (ec11169_4270_1_331 K ec_h0 ec_h1 sa Q s d) (ec11169_4270_1_524 K ec_h0 ec_h1 sa Q s C sz) → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 0) (ec11169_4270_1_524 K ec_h0 ec_h1 sa Q s C sz)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.false (nat_lit 2) (ec11169_4270_1_74 nw)) := by
  sorry

end

end Size

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade
end
end
