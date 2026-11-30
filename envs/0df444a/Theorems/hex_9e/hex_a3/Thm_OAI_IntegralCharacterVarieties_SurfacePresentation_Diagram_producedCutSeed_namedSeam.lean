-- Prove2me | Theorems.hex_9e.hex_a3.Thm_OAI_IntegralCharacterVarieties_SurfacePresentation_Diagram_producedCutSeed_namedSeam
-- name    : OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.producedCutSeed_namedSeam
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-30T18:22:51.620829+00:00
-- url     : https://prove2.me/theorems/9ea37d67-f985-58f9-b94d-9b7c012addd9
-- title:
--   OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.producedCutSeed_namedSeam: intermediate lemma from OpenAI, Integral points on character varieties of curves
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.producedMarkedValues_allSeams`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Integral points on character varieties of curves*, OpenAI Math Release, September 25, 2026, result family 27, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.producedCutSeed_namedSeam` of [lean/OAI/AlgebraicGeometry/CharacterVarieties/Seams/ProducedDiagram.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/AlgebraicGeometry/CharacterVarieties/Seams/ProducedDiagram.lean) at commit 3344da5, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram`, with `open scoped Classical Matrix`, `open OccurrenceIncidence VertexTable MatrixExpression NamedBandGrades HomTransport`):
--
--   ```lean
--   lemma producedCutSeed_namedSeam (s : S) :
--       SameFramedFlag (fun i : (i : Fin (arity s)) × Fin (D.childDim s i) => i.1.val)
--         ((D.namedSeamFrame s (D.producedCutSeed q hg P x b0 (.frame s false))).trans
--           (D.namedParentLinear s (D.producedCutSeed q hg P x b0)))
--         ((D.namedChildInverse s (D.producedCutSeed q hg P x b0)).trans
--           (D.namedSeamFrame s (D.producedCutSeed q hg P x b0 (.frame s true))))
--   ```
--
--   **Definitions.** The statement is written with `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.namedChildInverse` (definitions bundle `OAIQ529CVS000` of this split); `OAI.IntegralCharacterVarieties.SameFramedFlag`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.Punctures`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.Solution`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.bandCutParent`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.childDim`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.generatorRank`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.namedParentLinear`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.namedSeamFrame`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.producedCutSeed` and `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.Generator` (the published bundle `Def_OAICharVarSeams000`).
--
--   **Used by.** The proof of `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.producedMarkedValues_allSeams` of this split imports it.
-- source:
--   OpenAI, Integral points on character varieties of curves, OpenAI Math Release, September 25, 2026, https://github.com/openai/math (result family 27; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Integral-points-on-character-varieties-of-curves-September-25-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/AlgebraicGeometry/CharacterVarieties/Seams/ProducedDiagram.lean (declaration OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.producedCutSeed_namedSeam)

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
import Definitions.hex_c1.hex_28.Def_OAIQ529CVS000

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence VertexTable MatrixExpression NamedBandGrades HomTransport
variable {F S V R K : Type} {arity : S → ℕ} [CommRing R] [Field K] [Algebra R K]
    (D : Diagram F S V arity) (q : S)

variable [Finite V]
    (hg : 0 < D.genus (D.bandCutParent q))
    (P : D.Punctures R) (x : D.Solution P K)
    (b0 : Fin (D.boundaryCount (D.bandCutParent q)))
    (i0 : Fin (D.boundaryLength (D.bandCutParent q) b0))

omit [Finite V] in
lemma producedCutSeed_namedSeam (s : S) :
    SameFramedFlag (fun i : (i : Fin (arity s)) × Fin (D.childDim s i) => i.1.val)
      ((D.namedSeamFrame s (D.producedCutSeed q hg P x b0 (.frame s false))).trans
        (D.namedParentLinear s (D.producedCutSeed q hg P x b0)))
      ((D.namedChildInverse s (D.producedCutSeed q hg P x b0)).trans
        (D.namedSeamFrame s (D.producedCutSeed q hg P x b0 (.frame s true)))) := by
  sorry

end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end
