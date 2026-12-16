-- Prove2me | Theorems.hex_ba.hex_28.Thm_OAI_NumberTheory_Transcendence_Effective_eff_iff_computable_s844
-- name    : OAI.NumberTheory.Transcendence.Effective.eff_iff_computable_s844
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-16T19:17:57.742365+00:00
-- url     : https://prove2.me/theorems/ba2866a9-097a-5728-abf1-949e4c58b767
-- title:
--   OAI.NumberTheory.Transcendence.Effective.eff_iff_computable_s844: intermediate lemma from OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.NumberTheory.Transcendence.Effective.eff_iff_computable` of [lean/OAI/NumberTheory/Transcendence/Effective/StandardCode.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Effective/StandardCode.lean) at commit 0a7d702, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.NumberTheory.Transcendence.Effective`, with `open Encodable`, `open StandardCode`):
--
--   ```lean
--   theorem eff_iff_computable_s844 {f : α → β} : Eff f ↔ Computable f
--   ```
--
--   **Definitions.** The statement is written with `OAI.NumberTheory.Transcendence.Effective.ERep`, `OAI.NumberTheory.Transcendence.Effective.Eff` and `OAI.NumberTheory.Transcendence.Effective.repFun` (definitions bundle `OAIQ844VE006` of this split); `OAI.NumberTheory.Transcendence.Effective.StandardCode` (definitions bundle `OAIQ844VE259` of this split).
--
--   **Used by.** The proofs of `OAI.NumberTheory.EffectiveVojta.prescribed_correct_s844` and `OAI.NumberTheory.EffectiveVojta.solve_correct_s844` of this split import it.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Effective/StandardCode.lean (declaration OAI.NumberTheory.Transcendence.Effective.eff_iff_computable)

import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Computability.PartrecCode
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Data.Rat.Floor
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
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
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Localization.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_49.hex_72.Def_OAIQ844VE259

section

attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.Effective.repAlgEquiv _root_.OAI.NumberTheory.Transcendence.Effective.repAlgHom _root_.OAI.NumberTheory.Transcendence.Effective.repCommRingCatHom _root_.OAI.NumberTheory.Transcendence.Effective.repEmbedding _root_.OAI.NumberTheory.Transcendence.Effective.repRingEquiv _root_.OAI.NumberTheory.Transcendence.Effective.repWithBot _root_.OAI.NumberTheory.Transcendence.Effective.repWithTop
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective

open Encodable

universe u v

open StandardCode

variable {α : Type u} {β : Type v} [Primcodable α] [Primcodable β]
  [ERep α] [ERep β] [StandardCode α] [StandardCode β]

universe w

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem eff_iff_computable_s844 {f : α → β} : Eff f ↔ Computable f := by
  sorry

end OAI.NumberTheory.Transcendence.Effective
end
end
end
