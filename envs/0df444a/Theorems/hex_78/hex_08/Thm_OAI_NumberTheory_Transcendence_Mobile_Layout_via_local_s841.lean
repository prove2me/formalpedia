-- Prove2me | Theorems.hex_78.hex_08.Thm_OAI_NumberTheory_Transcendence_Mobile_Layout_via_local_s841
-- name    : OAI.NumberTheory.Transcendence.Mobile.Layout.via_local_s841
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-16T13:52:31.214089+00:00
-- url     : https://prove2.me/theorems/78085260-45aa-543b-9809-2817952e422f
-- title:
--   OAI.NumberTheory.Transcendence.Mobile.Layout.via_local_s841: intermediate lemma from OpenAI, Algebraic independence of odd zeta values
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.NumberTheory.Transcendence.MixedTate.Hoffman.algebraicIndependent_pi_oddZeta`, `OAI.NumberTheory.Transcendence.MixedTate.Hoffman.hoffman_basis_rat`, `OAI.NumberTheory.Transcendence.MixedTate.Hoffman.hoffman_basis_alg` and `OAI.NumberTheory.Transcendence.MixedTate.ZagierMZV.zagier_conjecture`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Algebraic independence of odd zeta values*, OpenAI Math Release, December 9, 2026, result family 382, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.NumberTheory.Transcendence.Mobile.Layout.via_local` of [lean/OAI/NumberTheory/Transcendence/Mobile/Steps.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Mobile/Steps.lean) at commit 0a7d702, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.NumberTheory.Transcendence.Mobile.Layout`, with `open Matrix`, `open PolyAction MatrixApprox Compiler`, `open Real (exp log)`, `open Arith`):
--
--   ```lean
--   lemma via_local_s841 (hw : w.Valid) (hl : w.Localizes) (hr : w.Remarks σ g)
--       (cont : ∀ y, UnitBound y →
--         let v := marked z σ g y
--         (∀ i, VecSmall (e.k * e.ℓ) (v.η i)) →
--         ∀ ctl u (f : Net w e.frameBound),
--         (∀ v' : e.Tray, Machine.Approx e.dust (e.stepPrec w.H) (v'.actual w ctl u) (v'.localized f ctl)) →
--         Trail G t r (3*e.dust) (e.stepPrec w.H - 5*e.quota) (v.localized f ctl)) :
--       LocalStep G w z t r (conjHom σ)
--   ```
--
--   **Definitions.** The statement is written with `OAI.NumberTheory.Transcendence.GQ`, `OAI.NumberTheory.Transcendence.Mobile.Layout`, `OAI.NumberTheory.Transcendence.Mobile.Config`, `OAI.NumberTheory.Transcendence.Mobile.Layout.Control`, `OAI.NumberTheory.Transcendence.Mobile.Layout.SampleIdx` and `OAI.NumberTheory.Transcendence.Mobile.Layout.Z` (definitions bundle `OAIQ841OZ000` of this split); `OAI.NumberTheory.Transcendence.Mobile.UnitBound` and `OAI.NumberTheory.Transcendence.Mobile.VecSmall` (definitions bundle `OAIQ841OZ001` of this split); `OAI.NumberTheory.Transcendence.Mobile.conjHom`, `OAI.NumberTheory.Transcendence.Mobile.Config.frameBound`, `OAI.NumberTheory.Transcendence.Mobile.Config.stepPrec`, `OAI.NumberTheory.Transcendence.Mobile.Layout.Net`, `OAI.NumberTheory.Transcendence.Mobile.Layout.SampleData`, `OAI.NumberTheory.Transcendence.Mobile.Layout.WorldData`, `OAI.NumberTheory.Transcendence.Mobile.Samples`, `OAI.NumberTheory.Transcendence.Mobile.World`, `OAI.NumberTheory.Transcendence.Mobile.World.Localizes`, `OAI.NumberTheory.Transcendence.Mobile.World.Remarks` and `OAI.NumberTheory.Transcendence.Mobile.World.Valid` (definitions bundle `OAIQ841OZ004` of this split); `OAI.NumberTheory.Transcendence.Mobile.Layout.quota` (definitions bundle `OAIQ841OZ008` of this split); `OAI.NumberTheory.Transcendence.Mobile.Layout.Big`, `OAI.NumberTheory.Transcendence.Mobile.Layout.Trail`, `OAI.NumberTheory.Transcendence.Mobile.Layout.Tray`, `OAI.NumberTheory.Transcendence.Mobile.Layout.dust`, `OAI.NumberTheory.Transcendence.Mobile.Layout.setup`, `OAI.NumberTheory.Transcendence.Mobile.Layout.Machine.Approx`, `OAI.NumberTheory.Transcendence.Mobile.Layout.Tray.actual` and `OAI.NumberTheory.Transcendence.Mobile.Layout.Tray.localized` (definitions bundle `OAIQ841OZ009` of this split); `OAI.NumberTheory.Transcendence.Mobile.Layout.LocalStep` and `OAI.NumberTheory.Transcendence.Mobile.Layout.marked` (definitions bundle `OAIQ841OZ020` of this split); `OAI.NumberTheory.Transcendence.Compiler.Strategy` (definitions bundle `OAIQ841OZ026` of this split).
--
--   **Used by.** The proofs of `OAI.NumberTheory.Transcendence.Mobile.Layout.arch_step_s841` and `OAI.NumberTheory.Transcendence.Mobile.Layout.terminal_step_s841` of this split import it.
-- source:
--   OpenAI, Algebraic independence of odd zeta values, OpenAI Math Release, December 9, 2026, https://github.com/openai/math (result family 382; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Algebraic-independence-of-odd-zeta-values-December-11-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Mobile/Steps.lean (declaration OAI.NumberTheory.Transcendence.Mobile.Layout.via_local)

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.Group.Pi.Units
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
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
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.DeriveFintype
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Instances.Matrix
import Definitions.hex_27.hex_05.Def_OAIQ841OZ020

section

attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instNormalGQpLocalGal _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open PolyAction MatrixApprox Compiler
open Real (exp log)
open Arith

variable {e : Layout} {w w' : e.WorldData} {z z' : e.SampleData}
  {G : Strategy e.setup} {t r : ℝ} {K : Type} [NormedField K] [CharZero K]

variable [Big e]

variable {σ : GQ} {g : GL e.B e.Z}

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma via_local_s841 (hw : w.Valid) (hl : w.Localizes) (hr : w.Remarks σ g)
    (cont : ∀ y, UnitBound y →
      let v := marked z σ g y
      (∀ i, VecSmall (e.k * e.ℓ) (v.η i)) →
      ∀ ctl u (f : Net w e.frameBound),
      (∀ v' : e.Tray, Machine.Approx e.dust (e.stepPrec w.H) (v'.actual w ctl u) (v'.localized f ctl)) →
      Trail G t r (3*e.dust) (e.stepPrec w.H - 5*e.quota) (v.localized f ctl)) :
    LocalStep G w z t r (conjHom σ) := by
  sorry

end OAI.NumberTheory.Transcendence.Mobile.Layout
end
end
end
