-- Prove2me | Theorems.hex_78.hex_30.Thm_OAI_IntegralCharacterVarieties_SurfacePresentation_Diagram_sigmaFinCongr_symm_val
-- name    : OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.sigmaFinCongr_symm_val
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-30T18:21:07.708881+00:00
-- url     : https://prove2.me/theorems/7830770c-f640-58ca-a57b-838864303732
-- title:
--   OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.sigmaFinCongr_symm_val: intermediate lemma from OpenAI, Integral points on character varieties of curves
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.producedMarkedValues_allSeams`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Integral points on character varieties of curves*, OpenAI Math Release, September 25, 2026, result family 27, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.sigmaFinCongr_symm_val` of [lean/OAI/AlgebraicGeometry/CharacterVarieties/Frames/ShortCoordinates.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/AlgebraicGeometry/CharacterVarieties/Frames/ShortCoordinates.lean) at commit 3344da5, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram`, with `open scoped Classical Matrix`):
--
--   ```lean
--   lemma sigmaFinCongr_symm_val {I J : Type} {n : I → ℕ} {m : J → ℕ}
--       (e : I ≃ J) (h : ∀ i,n i=m (e i)) (x : (j : J) × Fin (m j)) :
--       ((Equiv.sigmaCongr (β₁ := fun i=>Fin (n i)) (β₂ := fun j=>Fin (m j)) e (fun i=>finCongr (h i))).symm x).2.val=x.2.val
--   ```
--
--   **Used by.** The proofs of `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutFirstColumn_match`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutInheritedSeamColumns_coordinates`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutLastColumn_match`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.cutLastColumns_block`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.mirrorFirst_frameCoordinates`, `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.mirrorLast_frameCoordinates` and `OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.sigmaFinRefl_symm_val` of this split import it.
-- source:
--   OpenAI, Integral points on character varieties of curves, OpenAI Math Release, September 25, 2026, https://github.com/openai/math (result family 27; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Integral-points-on-character-varieties-of-curves-September-25-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/AlgebraicGeometry/CharacterVarieties/Frames/ShortCoordinates.lean (declaration OAI.IntegralCharacterVarieties.SurfacePresentation.Diagram.sigmaFinCongr_symm_val)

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

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
namespace IntegralCharacterVarieties.SurfacePresentation.Diagram
open scoped Classical Matrix
lemma sigmaFinCongr_symm_val {I J : Type} {n : I → ℕ} {m : J → ℕ}
    (e : I ≃ J) (h : ∀ i,n i=m (e i)) (x : (j : J) × Fin (m j)) :
    ((Equiv.sigmaCongr (β₁ := fun i=>Fin (n i)) (β₂ := fun j=>Fin (m j)) e (fun i=>finCongr (h i))).symm x).2.val=x.2.val := by
  sorry
end IntegralCharacterVarieties.SurfacePresentation.Diagram
end

end OAI
end
