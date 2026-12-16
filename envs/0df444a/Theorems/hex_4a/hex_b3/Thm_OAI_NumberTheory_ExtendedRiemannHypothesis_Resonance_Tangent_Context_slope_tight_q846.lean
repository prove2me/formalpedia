-- Prove2me | Theorems.hex_4a.hex_b3.Thm_OAI_NumberTheory_ExtendedRiemannHypothesis_Resonance_Tangent_Context_slope_tight_q846
-- name    : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Context.slope_tight_q846
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-16T16:49:26.621871+00:00
-- url     : https://prove2.me/theorems/4ab348de-ef43-5522-9d46-da230c235dbd
-- title:
--   OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Context.slope_tight_q846: intermediate lemma from OpenAI, The extended Riemann hypothesis for Dedekind zeta functions
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction`, `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_artinLFunction` and `OAI.NumberTheory.ERH.extended_riemann_hypothesis`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *The extended Riemann hypothesis for Dedekind zeta functions*, OpenAI Math Release, December 11, 2026, result family 384, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Context.slope_tight` of [lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Tangent/Power.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Tangent/Power.lean) at commit 0a7d702, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Context`, with `open OAI.NumberTheory.Transcendence.Tensor (Plane)`, `open Probes (Depth)`):
--
--   ```lean
--   theorem slope_tight_q846 (l : Tangent p p.psi) (hx : Ready p D i x)
--       (hw : Held V U x) {S : Set Plane}
--       (h : ∀ {P : Plane}, p.eta ≤ P 0 → U.support P ≤ p.B ^ 4 → P ∈ S) :
--       l.Tight i (l.rep D i x) S
--   ```
--
--   **Definitions.** The statement is written with `OAI.NumberTheory.ExtendedRiemannHypothesis.Cell`, `OAI.NumberTheory.ExtendedRiemannHypothesis.PL`, `OAI.NumberTheory.ExtendedRiemannHypothesis.View`, `OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support` and `OAI.NumberTheory.Transcendence.Tensor.Plane` (definitions bundle `OAIQ846ER000` of this split); `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Sig`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.eta` and `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi` (definitions bundle `OAIQ846ER001` of this split); `OAI.NumberTheory.ExtendedRiemannHypothesis.Probes.Depth` and `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Held` (definitions bundle `OAIQ846ER007` of this split); `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Setup` (definitions bundle `OAIQ846ER014` of this split); `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Ready` and `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Tight` (definitions bundle `OAIQ846ER027` of this split); `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Context` and `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.rep` (definitions bundle `OAIQ846ER041` of this split).
--
--   **Used by.** The proof of `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.depthTransfer_q846` of this split imports it.
-- source:
--   OpenAI, The extended Riemann hypothesis for Dedekind zeta functions, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 384; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Tangent/Power.lean (declaration OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Context.slope_tight)

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Ring.Prod
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Function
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
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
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
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Set.Defs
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
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Lipschitz
import Definitions.hex_ba.hex_c3.Def_OAIQ846ER041

section

attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)

open Probes (Depth)

variable {q : ℕ} {p : Params q} {l : Tangent p p.psi} {E : Type} {D : Depth q E}
  {n : ℕ} {V : View Plane E} {s : Setup p V n (ZMod q)}

variable {i h : ℕ} {x y : Sig n E (ZMod q)} {U : Cell}

namespace Context

variable (t : Context s D)

include t

set_option maxRecDepth 4000000 in
theorem slope_tight_q846 (l : Tangent p p.psi) (hx : Ready p D i x)
    (hw : Held V U x) {S : Set Plane}
    (h : ∀ {P : Plane}, p.eta ≤ P 0 → U.support P ≤ p.B ^ 4 → P ∈ S) :
    l.Tight i (l.rep D i x) S := by
  sorry

end Context

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end
