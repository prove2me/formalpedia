-- Prove2me | Theorems.hex_8c.hex_60.Thm_OAI_IntegralCharacterVarieties_SurfacePresentation_Diagram_frameValues_coordinates
-- name    : OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.frameValues_coordinates
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-30T18:21:07.828853+00:00
-- url     : https://prove2.me/theorems/8c60c0a0-9af7-53b5-bf7a-7f751c83c969
-- title:
--   OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.frameValues_coordinates: intermediate lemma from OpenAI, Integral points on character varieties of curves
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.producedMarkedValues_allSeams`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Integral points on character varieties of curves*, OpenAI Math Release, September 25, 2026, result family 27, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.frameValues_coordinates` of [lean/OAI/AlgebraicGeometry/CharacterVarieties/Frames/SeamCoordinates.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/AlgebraicGeometry/CharacterVarieties/Frames/SeamCoordinates.lean) at commit 3344da5, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram`, with `open scoped Classical Matrix`, `open OccurrenceIncidence VertexTable MatrixExpression`):
--
--   ```lean
--   lemma frameValues_coordinates (F : D.PortFrames (R:=K))
--       (p : LocalPort V D.ports.kind) (s : S) (b : Bool)
--       (hp : D.ports.attach p=(s,b))
--       (e : α ≃ (D.vertexRanks p.1).Columns p.2)
--       (f : β ≃ (D.vertexRanks p.1).Parent p.2)
--       (es : α ≃ Fin (D.seamDim s)) (fs : β ≃ Fin (D.seamDim s))
--       (he : (e.trans (D.portColumnIndex p)).trans
--         (finCongr (congrArg D.seamDim (congrArg Prod.fst hp)))=es)
--       (hf : (f.trans (D.portRowIndex p)).trans
--         (finCongr (congrArg D.seamDim (congrArg Prod.fst hp)))=fs) :
--       ((MatrixIso.unit (D.frameValues F s b)).reindex es fs).linearEquiv=
--         ((F p).reindex e f).linearEquiv
--   ```
--
--   **Definitions.** The statement is written with `OAI.IntegralCharacterVarieties.MatrixIso.linearEquiv`, `OAI.IntegralCharacterVarieties.MatrixIso.reindex`, `OAI.IntegralCharacterVarieties.MatrixIso.unit`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.LocalPort`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.PortAssembly`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.PortFrames`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.frameValues`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.portColumnIndex`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.portRowIndex`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.seamDim`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.vertexRanks`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.Kind.table`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.LocalRanks.Columns`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.LocalRanks.Parent`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.LocalRanks.fintypeColumns` and `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.LocalRanks` (the published bundle `Def_OAICharVarSeams000`).
--
--   **Used by.** The proofs of `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.lastShortCanonicalNew_frameCoordinates`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.lastShortOld_frameCoordinates`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.markedCut_inheritedSeams`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.mirrorFirst_frameCoordinates` and `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.mirrorLast_frameCoordinates` of this split import it.
-- source:
--   OpenAI, Integral points on character varieties of curves, OpenAI Math Release, September 25, 2026, https://github.com/openai/math (result family 27; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Integral-points-on-character-varieties-of-curves-September-25-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/AlgebraicGeometry/CharacterVarieties/Frames/SeamCoordinates.lean (declaration OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.frameValues_coordinates)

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
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
open OccurrenceIncidence VertexTable MatrixExpression
variable {F S V K : Type} {arity : S → ℕ} [Field K]
    (D : Diagram F S V arity)
    {α β : Type*} [Fintype α] [Fintype β]
lemma frameValues_coordinates (F : D.PortFrames (R:=K))
    (p : LocalPort V D.ports.kind) (s : S) (b : Bool)
    (hp : D.ports.attach p=(s,b))
    (e : α ≃ (D.vertexRanks p.1).Columns p.2)
    (f : β ≃ (D.vertexRanks p.1).Parent p.2)
    (es : α ≃ Fin (D.seamDim s)) (fs : β ≃ Fin (D.seamDim s))
    (he : (e.trans (D.portColumnIndex p)).trans
      (finCongr (congrArg D.seamDim (congrArg Prod.fst hp)))=es)
    (hf : (f.trans (D.portRowIndex p)).trans
      (finCongr (congrArg D.seamDim (congrArg Prod.fst hp)))=fs) :
    ((MatrixIso.unit (D.frameValues F s b)).reindex es fs).linearEquiv=
      ((F p).reindex e f).linearEquiv := by
  sorry

end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end
