-- Prove2me | Theorems.hex_73.hex_82.Thm_OAI_IntegralCharacterVarieties_NamedBandGrades_IdentifiedBand_transverse_frame_seam
-- name    : OAI.IntegralCharacterVarieties.NamedBandGrades.IdentifiedBand.transverse_frame_seam
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-30T18:24:34.570651+00:00
-- url     : https://prove2.me/theorems/7382d6bd-996a-58fd-90e4-9563aaf12e67
-- title:
--   OAI.IntegralCharacterVarieties.NamedBandGrades.IdentifiedBand.transverse_frame_seam: intermediate lemma from OpenAI, Integral points on character varieties of curves
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.producedMarkedValues_allSeams`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Integral points on character varieties of curves*, OpenAI Math Release, September 25, 2026, result family 27, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.IntegralCharacterVarieties.NamedBandGrades.IdentifiedBand.transverse_frame_seam` of [lean/OAI/AlgebraicGeometry/CharacterVarieties/Frames/Mirror.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/AlgebraicGeometry/CharacterVarieties/Frames/Mirror.lean) at commit 3344da5, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.IntegralCharacterVarieties.NamedBandGrades.IdentifiedBand`, with `open scoped Classical`, `open TwoFlagBand OccurrenceIncidence VertexTable`):
--
--   ```lean
--   lemma transverse_frame_seam (T : MatrixIso K (Fin r) (Fin r))
--       (v : Fin (w.shape.atomicBand.length+1)) (p : (w.shape.atomicBand.kind v).table.Port)
--       (hin : p≠(w.shape.atomicBand.kind v).input) (hout : p≠(w.shape.atomicBand.kind v).output) :
--       (w.mirrorVertexFrames T v ((w.shape.atomicBand.kind v).mirrorPort p)).reindex
--         ((w.shape.vertexAtoms v).seamColumns (w.shape.vertexAtoms v).mirror
--           p ((w.shape.atomicBand.kind v).mirrorPort p) ((w.shape.atomicBand.kind v).mirrorChild p)
--           (fun a => ((w.shape.vertexAtoms v).mirror_atoms ⟨p,some a⟩).symm))
--         (finCongr ((w.shape.vertexAtoms v).rank_of_atoms (w.shape.vertexAtoms v).mirror
--           ((w.shape.vertexAtoms v).mirror_atoms ⟨p,none⟩).symm))=w.vertexFrames v p
--   ```
--
--   **Definitions.** The statement is written with `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.AtomicData.mirror_atoms`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.AtomicData.rank_of_atoms` and `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.AtomicData.seamColumns` (definitions bundle `OAIQ529CVS000` of this split); `OAI.IntegralCharacterVarieties.MatrixIso`, `OAI.IntegralCharacterVarieties.MatrixIso.reindex`, `OAI.IntegralCharacterVarieties.NamedBandGrades.IdentifiedBand`, `OAI.IntegralCharacterVarieties.TwoFlagBand.Secondary`, `OAI.IntegralCharacterVarieties.NamedBandGrades.IdentifiedBand.mirrorVertexFrames`, `OAI.IntegralCharacterVarieties.NamedBandGrades.IdentifiedBand.vertexFrames`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable`, `OAI.IntegralCharacterVarieties.TwoFlagBand.RankShape.Atom`, `OAI.IntegralCharacterVarieties.TwoFlagBand.RankShape.atomicBand`, `OAI.IntegralCharacterVarieties.TwoFlagBand.RankShape.vertexAtoms`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.AtomicData`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.AtomicData.localRanks`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.AtomicData.mirror`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.AtomicData.rank`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.Kind.input`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.Kind.mirror`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.Kind.mirrorChild`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.Kind.mirrorEnd`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.Kind.mirrorPort`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.Kind.output`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.Kind.table`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.LocalRanks.Columns`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.LocalRanks.Parent`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.LocalRanks.fintypeColumns`, `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.LocalRanks` and `OAI.IntegralCharacterVarieties.OccurrenceIncidence.VertexTable.RealizedBand` (the published bundle `Def_OAICharVarSeams000`).
--
--   **Used by.** The proofs of `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.markedCut_negativeSeams` and `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.markedCut_positiveSeams` of this split import it.
-- source:
--   OpenAI, Integral points on character varieties of curves, OpenAI Math Release, September 25, 2026, https://github.com/openai/math (result family 27; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Integral-points-on-character-varieties-of-curves-September-25-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/AlgebraicGeometry/CharacterVarieties/Frames/Mirror.lean (declaration OAI.IntegralCharacterVarieties.NamedBandGrades.IdentifiedBand.transverse_frame_seam)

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
namespace IntegralCharacterVarieties.NamedBandGrades.IdentifiedBand
open scoped Classical
open TwoFlagBand OccurrenceIncidence VertexTable
variable {K : Type} [Field K] {n r : ℕ} {s : Fin n → ℕ}
    {f h : (((i : Fin n) × Fin (s i)) → K) ≃ₗ[K] (Fin r → K)}
    (w : IdentifiedBand s f h)

lemma transverse_frame_seam (T : MatrixIso K (Fin r) (Fin r))
    (v : Fin (w.shape.atomicBand.length+1)) (p : (w.shape.atomicBand.kind v).table.Port)
    (hin : p≠(w.shape.atomicBand.kind v).input) (hout : p≠(w.shape.atomicBand.kind v).output) :
    (w.mirrorVertexFrames T v ((w.shape.atomicBand.kind v).mirrorPort p)).reindex
      ((w.shape.vertexAtoms v).seamColumns (w.shape.vertexAtoms v).mirror
        p ((w.shape.atomicBand.kind v).mirrorPort p) ((w.shape.atomicBand.kind v).mirrorChild p)
        (fun a => ((w.shape.vertexAtoms v).mirror_atoms ⟨p,some a⟩).symm))
      (finCongr ((w.shape.vertexAtoms v).rank_of_atoms (w.shape.vertexAtoms v).mirror
        ((w.shape.vertexAtoms v).mirror_atoms ⟨p,none⟩).symm))=w.vertexFrames v p := by
  sorry

end IntegralCharacterVarieties.NamedBandGrades.IdentifiedBand
end

end OAI
end
