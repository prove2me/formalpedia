-- Prove2me | Theorems.hex_75.hex_c4.Thm_OAI_Analysis_Fourier_WavePackets_PeriodicQuaternionicSolution_parameter_base_of_jets
-- name    : OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicSolution.parameter_base_of_jets
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-01T13:23:53.561438+00:00
-- url     : https://prove2.me/theorems/75c4ca9f-3338-54c3-bf40-12be8881ff18
-- title:
--   OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicSolution.parameter_base_of_jets: intermediate lemma from OpenAI, Local smoothing for the Euclidean wave equation
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.Analysis.Fourier.LocalSmoothing.Comparator.euclidean_local_smoothing`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Local smoothing for the Euclidean wave equation*, OpenAI Math Release, October 25, 2026, result family 79, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicSolution.parameter_base_of_jets` of [lean/OAI/Analysis/Fourier/WavePackets/Dirichlet/ParameterBase.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Analysis/Fourier/WavePackets/Dirichlet/ParameterBase.lean) at commit 3344da5, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.Analysis.Fourier.WavePackets`, with `open Set Metric Module OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore`, `open OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder`, `open scoped ContDiff ComplexOrder Matrix.Norms.Elementwise`):
--
--   ```lean
--   theorem PeriodicQuaternionicSolution.parameter_base_of_jets
--       (S : PeriodicQuaternionicSolution D)
--       (C : OAI.Analysis.PDE.Schauder.ParameterJetFields D.defining α U e b)
--       (J : OAI.Analysis.PDE.Schauder.LatticeJetLifts hΩK α e b) (hα : 0 ≤ α) (_ : α ≤ 1)
--       {z₀ : Z} (hz₀ : z₀ ∈ U)
--       (hJ : ∀ x : {x | D.defining x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.jacobian z₀) x = ContinuousLinearMap.id ℝ E)
--       (hK : ∀ x : {x | D.defining x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.curvature z₀) x = 0)
--       (hB : ∀ x : {x | D.defining x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.background z₀) x =
--         fderiv ℝ (fderiv ℝ D.background) x)
--       (hF : ∀ x : {x | D.defining x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.source z₀) x = D.density x)
--       (v₀ : X) (g : H)
--       (hv₂ : ∀ x : {x | D.defining x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative v₀.val x =
--         fderiv ℝ (fderiv ℝ S.u) x)
--       (hg₂ : ∀ x : {x | D.defining x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative g x =
--         fderiv ℝ (fderiv ℝ (fun y => D.background y + S.u y)) x) :
--         C.jacobian z₀ = OAI.Analysis.Normed.Function.Holder.HolderMap.constant (ContinuousLinearMap.id ℝ E) ∧
--         C.curvature z₀ = OAI.Analysis.Normed.Function.Holder.HolderMap.constant 0 ∧
--         C.background z₀ + J.second v₀ = OAI.Analysis.Normed.Function.Holder.C2Holder.hessianCLM g ∧
--         C.periodicOperator J D.defining_periodic hα (z₀,v₀) = 0 ∧
--         C.PositiveAt J hα (z₀,v₀)
--   ```
--
--   **Definitions.** The statement is written with `OAI.Analysis.PDE.Schauder.LatticeJetLifts` and `OAI.Analysis.PDE.Schauder.ParameterJetFields` (definitions bundle `OAIQ538LSB000` of this split); `OAI.Analysis.Calculus.Quaternion.fourSlots`, `OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicData`, `OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicSolution`, `OAI.Analysis.Fourier.WavePackets.instNormedAddCommGroupContinuousLinearMapRealIdCoordinateSpaceOfNatNat_2`, `OAI.Analysis.Fourier.WavePackets.instNormedSpaceRealContinuousLinearMapIdCoordinateSpaceOfNatNat_2`, `OAI.Analysis.PDE.Dirichlet.CoordinateSpace`, `OAI.Analysis.PDE.Schauder.latticeJetsSecondGroup`, `OAI.Analysis.PDE.Schauder.latticeJetsSecondSpace`, `OAI.Analysis.Normed.Function.Holder.C2Holder`, `OAI.Analysis.Normed.Function.Holder.DistinctPairs`, `OAI.Analysis.Normed.Function.Holder.HolderMap`, `OAI.Analysis.Normed.Function.Holder.LatticeHolderSpace`, `OAI.Analysis.Normed.Function.Holder.SecondJetAmbient`, `OAI.Analysis.Normed.Function.Holder.firstDerivativeNormedSpace`, `OAI.Analysis.Normed.Function.Holder.holderGraph`, `OAI.Analysis.Normed.Function.Holder.latticeHolder`, `OAI.Analysis.Normed.Function.Holder.secondDerivativeNormedGroup`, `OAI.Analysis.Normed.Function.Holder.secondDerivativeNormedSpace`, `OAI.Analysis.Normed.Function.Holder.secondJetGraph`, `OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace`, `OAI.Analysis.Normed.Function.Holder.C2Holder.hessianCLM`, `OAI.Analysis.Normed.Function.Holder.C2Holder.latticeDirichlet`, `OAI.Analysis.Normed.Function.Holder.C2Holder.operatorSecondDerivativeNormedGroup`, `OAI.Analysis.Normed.Function.Holder.C2Holder.operatorSecondDerivativeNormedSpace`, `OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative`, `OAI.Analysis.Normed.Function.Holder.HolderMap.constant` and `OAI.Analysis.Normed.Function.Holder.HolderMap.value` (definitions bundle `OAIQ538LSB012` of this split); `OAI.Analysis.PDE.Schauder.ParameterJetFields.PositiveAt` and `OAI.Analysis.PDE.Schauder.ParameterJetFields.periodicOperator` (definitions bundle `OAIQ538LSB013` of this split).
--
--   **Used by.** The proof of `OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicSolution.exists_positive_parameter_family` of this split imports it.
-- source:
--   OpenAI, Local smoothing for the Euclidean wave equation, OpenAI Math Release, October 25, 2026, https://github.com/openai/math (result family 79; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Local-smoothing-for-the-Euclidean-wave-equation-October-25-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Analysis/Fourier/WavePackets/Dirichlet/ParameterBase.lean (declaration OAI.Analysis.Fourier.WavePackets.PeriodicQuaternionicSolution.parameter_base_of_jets)

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.BoxIntegral.Box.SubboxInduction
import Mathlib.Analysis.BoxIntegral.Partition.Measure
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Partial
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Harmonic.Analytic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.FourierMultiplier
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Group.Submodule
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.CompleteCodomain
import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Quaternion
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Pi.Interval
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Covering.Besicovitch
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Tactic
import Mathlib.Tactic.Choose
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.MetricSpace.CoveringNumbers
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Sequences
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Topology.UniformSpace.CompleteSeparated
import Mathlib.Topology.UnitInterval
import Definitions.hex_81.hex_1f.Def_OAIQ538LSB005

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.Analysis.Fourier.WavePackets

open Set Metric Module OAI.Analysis.Calculus.Quaternion OAI.Analysis.PDE.Dirichlet OAI.LinearAlgebra.Moore
open OAI.Analysis.PDE.Schauder OAI.Analysis.Normed.Function.Holder
open scoped ContDiff ComplexOrder Matrix.Norms.Elementwise

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
  {m : ℕ} {P V ι : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype ι]
  {e : OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4 ≃L[ℝ] P × V} {b : Basis ι ℝ P}
  {D : PeriodicQuaternionicData OAI.Analysis.Calculus.Quaternion.fourSlots e b}
  {α : ℝ} {U : Set Z}
  {hΩK : {x | D.defining x < 0} ⊆ {x | D.defining x ≤ 0}}

local notation "E" => OAI.Analysis.PDE.Dirichlet.CoordinateSpace m 4
local notation "H" => OAI.Analysis.Normed.Function.Holder.C2Holder (F := ℝ) hΩK α
local notation "X" => OAI.Analysis.Normed.Function.Holder.C2Holder.LatticeDirichletSpace (hΩK := hΩK) (α := α) e b
attribute [local instance] OAI.Analysis.PDE.Schauder.latticeJetsDualGroup OAI.Analysis.PDE.Schauder.latticeJetsDualSpace
  OAI.Analysis.PDE.Schauder.latticeJetsSecondGroup OAI.Analysis.PDE.Schauder.latticeJetsSecondSpace

attribute [local instance] OAI.Analysis.Fourier.WavePackets.instNormedAddCommGroupContinuousLinearMapRealIdCoordinateSpaceOfNatNat_2
attribute [local instance] OAI.Analysis.Fourier.WavePackets.instNormedSpaceRealContinuousLinearMapIdCoordinateSpaceOfNatNat_2
local instance instNormedAddCommGroupContinuousLinearMapRealIdCoordinateSpaceOfNatNat_3_r15cf29_1 : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance instNormedSpaceRealContinuousLinearMapIdCoordinateSpaceOfNatNat_3_r15cf29_1 : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] E) := inferInstance
local instance instNormedAddCommGroupC2HolderCoordinateSpaceOfNatNatRealOfPredLtDefiningLe_r15cf29_1 : NormedAddCommGroup H := inferInstance
local instance instNormedSpaceRealC2HolderCoordinateSpaceOfNatNatOfPredLtDefiningLe_r15cf29_1 : NormedSpace ℝ H := inferInstance
local instance instModuleRealC2HolderCoordinateSpaceOfNatNatOfPredLtDefiningLe_r15cf29_1 : Module ℝ H := inferInstance
local instance instIsBoundedSMulRealC2HolderCoordinateSpaceOfNatNatOfPredLtDefiningLe_r15cf29_1 : IsBoundedSMul ℝ H := NormedSpace.toIsBoundedSMul
local instance instContinuousSMulRealC2HolderCoordinateSpaceOfNatNatOfPredLtDefiningLe_r15cf29_1 : ContinuousSMul ℝ H := IsBoundedSMul.continuousSMul
local instance instAddZeroClassC2HolderCoordinateSpaceOfNatNatRealOfPredLtDefiningLe_r15cf29_1 : AddZeroClass H := inferInstance
omit [CompleteSpace Z] in
theorem PeriodicQuaternionicSolution.parameter_base_of_jets
    (S : PeriodicQuaternionicSolution D)
    (C : OAI.Analysis.PDE.Schauder.ParameterJetFields D.defining α U e b)
    (J : OAI.Analysis.PDE.Schauder.LatticeJetLifts hΩK α e b) (hα : 0 ≤ α) (_ : α ≤ 1)
    {z₀ : Z} (hz₀ : z₀ ∈ U)
    (hJ : ∀ x : {x | D.defining x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.jacobian z₀) x = ContinuousLinearMap.id ℝ E)
    (hK : ∀ x : {x | D.defining x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.curvature z₀) x = 0)
    (hB : ∀ x : {x | D.defining x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.background z₀) x =
      fderiv ℝ (fderiv ℝ D.background) x)
    (hF : ∀ x : {x | D.defining x ≤ 0}, OAI.Analysis.Normed.Function.Holder.HolderMap.value (C.source z₀) x = D.density x)
    (v₀ : X) (g : H)
    (hv₂ : ∀ x : {x | D.defining x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative v₀.val x =
      fderiv ℝ (fderiv ℝ S.u) x)
    (hg₂ : ∀ x : {x | D.defining x ≤ 0}, OAI.Analysis.Normed.Function.Holder.C2Holder.secondDerivative g x =
      fderiv ℝ (fderiv ℝ (fun y => D.background y + S.u y)) x) :
      C.jacobian z₀ = OAI.Analysis.Normed.Function.Holder.HolderMap.constant (ContinuousLinearMap.id ℝ E) ∧
      C.curvature z₀ = OAI.Analysis.Normed.Function.Holder.HolderMap.constant 0 ∧
      C.background z₀ + J.second v₀ = OAI.Analysis.Normed.Function.Holder.C2Holder.hessianCLM g ∧
      C.periodicOperator J D.defining_periodic hα (z₀,v₀) = 0 ∧
      C.PositiveAt J hα (z₀,v₀) := by
  sorry

end OAI.Analysis.Fourier.WavePackets
end
end
