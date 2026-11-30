-- Prove2me | Theorems.hex_c5.hex_68.Thm_OAI_IntegralCharacterVarieties_MatrixIso_sameFramedFlag_of_matching_coordinates
-- name    : OAI.IntegralCharacterVarieties.MatrixIso.sameFramedFlag_of_matching_coordinates
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-30T18:21:07.420067+00:00
-- url     : https://prove2.me/theorems/c5686c0f-5517-5532-8606-d4209b67a065
-- title:
--   OAI.IntegralCharacterVarieties.MatrixIso.sameFramedFlag_of_matching_coordinates: intermediate lemma from OpenAI, Integral points on character varieties of curves
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.producedMarkedValues_allSeams`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Integral points on character varieties of curves*, OpenAI Math Release, September 25, 2026, result family 27, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.IntegralCharacterVarieties.MatrixIso.sameFramedFlag_of_matching_coordinates` of [lean/OAI/AlgebraicGeometry/CharacterVarieties/Frames/FramedFlags.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/AlgebraicGeometry/CharacterVarieties/Frames/FramedFlags.lean) at commit 3344da5, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.IntegralCharacterVarieties.MatrixIso`, with `open scoped Classical Matrix`):
--
--   ```lean
--   lemma sameFramedFlag_of_matching_coordinates (a : α → ℕ)
--       (x : MatrixIso R α β) (y : MatrixIso R γ δ)
--       (m : α ≃ γ) (n : β ≃ δ)
--       (e : α' ≃ α) (f : β' ≃ β) (em : α' ≃ γ) (fn : β' ≃ δ)
--       (he : e.trans m=em) (hf : f.trans n=fn) (a' : α' → ℕ)
--       (x' y' : (α' → R) ≃ₗ[R] (β' → R))
--       (ha : ∀ i,a (e i)=a' i)
--       (hx : (x.reindex e f).linearEquiv=x')
--       (hy : (y.reindex em fn).linearEquiv=y')
--       (hh : SameFramedFlag a' x' y') :
--       SameFramedFlag a x.linearEquiv (y.reindex m n).linearEquiv
--   ```
--
--   **Definitions.** The statement is written with `OAI.IntegralCharacterVarieties.MatrixIso`, `OAI.IntegralCharacterVarieties.SameFramedFlag`, `OAI.IntegralCharacterVarieties.MatrixIso.linearEquiv` and `OAI.IntegralCharacterVarieties.MatrixIso.reindex` (the published bundle `Def_OAICharVarSeams000`).
--
--   **Used by.** The proof of `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutFirst_localFrameFlag` of this split imports it.
-- source:
--   OpenAI, Integral points on character varieties of curves, OpenAI Math Release, September 25, 2026, https://github.com/openai/math (result family 27; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Integral-points-on-character-varieties-of-curves-September-25-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/AlgebraicGeometry/CharacterVarieties/Frames/FramedFlags.lean (declaration OAI.IntegralCharacterVarieties.MatrixIso.sameFramedFlag_of_matching_coordinates)

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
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
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.GroupTheory.Perm.List
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Logic.Equiv.Bool
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Sum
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
import Mathlib.Order.ModularLattice
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_09.hex_a4.Def_OAICharVarSeams000

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace IntegralCharacterVarieties.MatrixIso
open scoped Classical Matrix
variable {R α β α' β' : Type*} [CommRing R] [Fintype α] [Fintype β]
    [Fintype α'] [Fintype β']
variable {γ δ : Type*} [Fintype γ] [Fintype δ]
lemma sameFramedFlag_of_matching_coordinates (a : α → ℕ)
    (x : MatrixIso R α β) (y : MatrixIso R γ δ)
    (m : α ≃ γ) (n : β ≃ δ)
    (e : α' ≃ α) (f : β' ≃ β) (em : α' ≃ γ) (fn : β' ≃ δ)
    (he : e.trans m=em) (hf : f.trans n=fn) (a' : α' → ℕ)
    (x' y' : (α' → R) ≃ₗ[R] (β' → R))
    (ha : ∀ i,a (e i)=a' i)
    (hx : (x.reindex e f).linearEquiv=x')
    (hy : (y.reindex em fn).linearEquiv=y')
    (hh : SameFramedFlag a' x' y') :
    SameFramedFlag a x.linearEquiv (y.reindex m n).linearEquiv := by
  sorry
end IntegralCharacterVarieties.MatrixIso
end

end OAI
end
