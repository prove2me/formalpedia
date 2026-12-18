-- Prove2me | Theorems.hex_a8.hex_fb.Thm_OAI_NumberTheory_Transcendence_CurvePeriods_Bridge_Script_term_thin_q847
-- name    : OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script.term_thin_q847
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-17T22:27:39.153987+00:00
-- url     : https://prove2.me/theorems/a8fbee4a-6b21-5613-92d8-51bcf12e3899
-- title:
--   OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script.term_thin_q847: intermediate lemma from OpenAI, Curve-period approximation and subspace results (openai/math family 382, Lean-only)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.NumberTheory.Transcendence.CurvePeriods.irrationality_exponent`, `OAI.NumberTheory.Transcendence.CurvePeriods.polynomial_approximation`, `OAI.NumberTheory.Transcendence.CurvePeriods.simultaneous_approximation`, `OAI.NumberTheory.Transcendence.CurvePeriods.projective_subspace`, `OAI.NumberTheory.Transcendence.CurvePeriods.integer_subspace`, `OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.polynomial_approximation` and `OAI.NumberTheory.Transcendence.CurvePeriods.PiApproximation.simultaneous_approximation`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Curve-period approximation and subspace results (openai/math family 382, Lean-only)*, OpenAI Math Release, December 12, 2026, result family 382, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script.term_thin` of [lean/OAI/NumberTheory/Transcendence/CurvePeriods/Bridge/Recovery.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/CurvePeriods/Bridge/Recovery.lean) at commit 0a7d702, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script`, with `open Pace Seed MvPolynomial Tiles`, `open scoped Matrix Kronecker`, `open Shape`):
--
--   ```lean
--   theorem term_thin_q847 {D : Type} [Fintype D] (e : n ↪ Lane L)
--       (U : Matrix GIdx D 𝕡) (V : Matrix D GIdx 𝕡) :
--       Res (C ∘ thinMesh t p Y D) (exportTensor (S.playOne e (U * V) j))
--   ```
--
--   **Definitions.** The statement is written with `OAI.NumberTheory.Transcendence.CurvePeriods.Pace`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Buffer`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.M`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Poly`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Rep`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.cMask`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.copies`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.spare`, `OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Lane`, `OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Samples`, `OAI.NumberTheory.Transcendence.CurvePeriods.Pace.Vars`, `OAI.NumberTheory.Transcendence.CurvePeriods.Pace.m`, `OAI.NumberTheory.Transcendence.CurvePeriods.Seed.Cells`, `OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Idx`, `OAI.NumberTheory.Transcendence.CurvePeriods.Shape.Res`, `OAI.NumberTheory.Transcendence.CurvePeriods.Shape.mesh`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Deck`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.GateIdx`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Head`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Rest`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Track` and `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Tiles.Tracks` (definitions bundle `OAIQ847CP001` of this split); `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Aft`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Format`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.K₁`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script`, `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.thinMesh` and `OAI.NumberTheory.Transcendence.CurvePeriods.Clock.Idx.instFintype` (definitions bundle `OAIQ847CP005` of this split); `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.exportTensor` and `OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script.playOne` (definitions bundle `OAIQ847CP019` of this split).
--
--   **Used by.** The proof of `OAI.NumberTheory.Transcendence.CurvePeriods.GateKeyFromArm.assembled_q847` of this split imports it.
-- source:
--   OpenAI, Curve-period approximation and subspace results (openai/math family 382, Lean-only), OpenAI Math Release, December 12, 2026, https://github.com/openai/math (result family 382; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/docs/382.md; Apache License 2.0); Lean: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/CurvePeriods/Bridge/Recovery.lean (declaration OAI.NumberTheory.Transcendence.CurvePeriods.Bridge.Script.term_thin)

import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.Defs
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Composition
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Cast.Field
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.TensorProduct.Basic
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
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.UniformSpace.Matrix
import Definitions.hex_49.hex_2b.Def_OAIQ847CP019

section

attribute [-instance] _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Curves.Cover.instFintypeFiber _root_.OAI.NumberTheory.Transcendence.Curves.LoopChar.instFunLikeπpathComplex _root_.OAI.NumberTheory.Transcendence.Curves.Realization.Model.instFintypePfiberElemComplexBaseProj _root_.OAI.NumberTheory.Transcendence.Curves.Series.instFintypeTWordsOfFinite _root_.OAI.NumberTheory.Transcendence.Curves.instFintypeWordOfFinite _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact _root_.OAI.NumberTheory.Transcendence.Arith.Dioph.instIsAlgebraicAlgClosureRat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.CurvePeriods.Bridge

set_option maxSynthPendingDepth 4
open Pace Seed MvPolynomial Tiles
open scoped Matrix Kronecker

variable {L : ℕ} {t : Tiles} {p : Pace L} {Y n : Type} [Fintype Y] [DecidableEq Y]
variable [Fintype n] {e : n ↪ Lane L} {s : ℕ} {hi : Matrix n n ℂ}

open Shape

namespace Script
variable (S : Script t p Y s (Poly L)) (j : Rep L)

local notation "GIdx" => t.GateIdx p Y
local notation "𝔽" => Fore t p Y
local notation "𝕡" => Poly L

variable [NeZero (M p)]

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem term_thin_q847 {D : Type} [Fintype D] (e : n ↪ Lane L)
    (U : Matrix GIdx D 𝕡) (V : Matrix D GIdx 𝕡) :
    Res (C ∘ thinMesh t p Y D) (exportTensor (S.playOne e (U * V) j)) := by
  sorry

open scoped Matrix.Norms.Operator OAI.NumberTheory.Transcendence.MvPolynomialNorm

end Script
end OAI.NumberTheory.Transcendence.CurvePeriods.Bridge
end
end
end
