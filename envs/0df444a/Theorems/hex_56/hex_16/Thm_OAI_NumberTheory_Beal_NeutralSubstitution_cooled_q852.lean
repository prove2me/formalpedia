-- Prove2me | Theorems.hex_56.hex_16.Thm_OAI_NumberTheory_Beal_NeutralSubstitution_cooled_q852
-- name    : OAI.NumberTheory.Beal.NeutralSubstitution.cooled_q852
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-18T02:59:58.134943+00:00
-- url     : https://prove2.me/theorems/5616b244-18b6-5368-afa1-1c10655d576c
-- title:
--   OAI.NumberTheory.Beal.NeutralSubstitution.cooled_q852: intermediate lemma from OpenAI, Beal's conjecture and primes of order three (openai/math family 385)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `Beal_Conjecture`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Beal's conjecture and primes of order three (openai/math family 385)*, OpenAI Math Release, December 14, 2026, result family 385, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.NumberTheory.Beal.NeutralSubstitution.cooled` of [lean/OAI/NumberTheory/Beal/NeutralSubstitution/Transmission.lean](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/NeutralSubstitution/Transmission.lean) at commit d8a83e9, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.NumberTheory.Beal.NeutralSubstitution`, with `open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter`, `open Cone ProbeCalculus WindowPrice Profile Spectral`, `open scoped Classical`):
--
--   ```lean
--   lemma cooled_q852 [IsGalois ℚ K] [JetAPI K]
--       (hv : v ∉ S) (ht : ∀ j, 0 ≤ Y.t j) (hT : T.Pure)
--       {δ r : ℝ} (hδ : 0 < δ) (hr : r ∈ Set.Icc (0 : ℝ) 1)
--       (hs : ∀ i, v.resPrime ∈ denominators s.band (a.D i) →
--         (v.abv (discr K) = 1 ∧ Supply s Y T hk δ v) ∧ r = cooling s.band δ v.resPrime) :
--       (P.W v κ).cost (T + Y.star a hd hk) ≤ r * P.C.cost (T + Y.taps 0) +
--         (1-r) * P.C.cost (T + Y.star a hd hk)
--   ```
--
--   **Definitions.** The statement is written with `OAI.NumberTheory.Beal.Cone.Env`, `OAI.NumberTheory.Beal.WindowPrice.Cmd` and `OAI.NumberTheory.Beal.WindowPrice.Test` (definitions bundle `OAIQ852BL000` of this split); `OAI.NumberTheory.Transcendence.Arith.FinPlace`, `OAI.NumberTheory.Transcendence.Arith.FinPlace.abv` and `OAI.NumberTheory.Transcendence.Arith.FinPlace.resPrime` (definitions bundle `OAIQ852BL001` of this split); `OAI.NumberTheory.Beal.JetAPI`, `OAI.NumberTheory.Beal.Profiles`, `OAI.NumberTheory.Beal.frob`, `OAI.NumberTheory.Beal.NeutralSubstitution.Signals`, `OAI.NumberTheory.Beal.Spectral.Input` and `OAI.NumberTheory.Beal.WindowPrice.TestPrice` (definitions bundle `OAIQ852BL005` of this split); `OAI.NumberTheory.Beal.NeutralSubstitution.cooling`, `OAI.NumberTheory.Beal.NeutralSubstitution.denominators` and `OAI.NumberTheory.Beal.WindowPrice.Test.Pure` (definitions bundle `OAIQ852BL006` of this split); `OAI.NumberTheory.Beal.NeutralSubstitution.Aux`, `OAI.NumberTheory.Beal.NeutralSubstitution.Supply`, `OAI.NumberTheory.Beal.WindowPrice.System`, `OAI.NumberTheory.Beal.NeutralSubstitution.Signals.star` and `OAI.NumberTheory.Beal.NeutralSubstitution.Signals.taps` (definitions bundle `OAIQ852BL010` of this split).
--
--   **Used by.** The proof of `OAI.NumberTheory.Beal.NeutralSubstitution.rule_q852` of this split imports it.
-- source:
--   OpenAI, Beal's conjecture and primes of order three (openai/math family 385), OpenAI Math Release, December 14, 2026, https://github.com/openai/math (result family 385; paper: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/385.md; Apache License 2.0); Lean: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/NeutralSubstitution/Transmission.lean (declaration OAI.NumberTheory.Beal.NeutralSubstitution.cooled)

import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Module.Field
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Countable.Defs
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.LinearAlgebra.FreeModule.ModN
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Quotient.Defs
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.CountableInter
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Filter.Ultrafilter.Defs
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Frobenius
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import Mathlib.RingTheory.Invariant.Galois
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.WithTop
import Definitions.hex_02.hex_b5.Def_OAIQ852BL010

section

attribute [-instance] _root_.OAI.Combinatorics.WeakComposition.instFintype _root_.OAI.NumberTheory.Beal.Width.Res.instField _root_.OAI.NumberTheory.Beal.Width.Res.instFintype _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Beal.NeutralSubstitution

open Real NumberField OAI.NumberTheory.Transcendence.Arith Filter
open Cone ProbeCalculus WindowPrice Profile Spectral
open scoped Classical

variable {K : Type} [Field K] [NumberField K]

variable {X : Type} [Finite X] [Nonempty X] {A : Env X}
  {J : Type} [Fintype J] (Y : Signals K A J)

variable {s : Input K} {S : Finset (FinPlace K)} {d : ℝ} {p : Nat.Primes} {m : ℕ}
  (a : Aux s frob S d p m) (hd : 0 ≤ d) {κ : ℝ} (hk : 0 < κ)
  {v : FinPlace K}

variable [Profiles] (P : System K) (T : Test K A)

lemma cooled_q852 [IsGalois ℚ K] [JetAPI K]
    (hv : v ∉ S) (ht : ∀ j, 0 ≤ Y.t j) (hT : T.Pure)
    {δ r : ℝ} (hδ : 0 < δ) (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hs : ∀ i, v.resPrime ∈ denominators s.band (a.D i) →
      (v.abv (discr K) = 1 ∧ Supply s Y T hk δ v) ∧ r = cooling s.band δ v.resPrime) :
    (P.W v κ).cost (T + Y.star a hd hk) ≤ r * P.C.cost (T + Y.taps 0) +
      (1-r) * P.C.cost (T + Y.star a hd hk) := by
  sorry

end OAI.NumberTheory.Beal.NeutralSubstitution
end
end
end
