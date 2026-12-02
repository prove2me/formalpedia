-- Prove2me | Theorems.hex_b9.hex_c1.Thm_OAI_DefocusingNLS_spectralWeakChain_robin_C1_at_core
-- name    : OAI.DefocusingNLS.spectralWeakChain_robin_C1_at_core
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-01T06:42:17.635487+00:00
-- url     : https://prove2.me/theorems/b9c1cc3e-1f17-5ae5-a796-fde15d9e3053
-- title:
--   OAI.DefocusingNLS.spectralWeakChain_robin_C1_at_core: intermediate lemma from OpenAI, Stable self-similar blowup for a supercritical defocusing Schrödinger equation on the torus
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.DefocusingNLS.stable_blowup`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Stable self-similar blowup for a supercritical defocusing Schrödinger equation on the torus*, OpenAI Math Release, September 24, 2026, result family 371, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.DefocusingNLS.spectralWeakChain_robin_C1_at_core` of [lean/OAI/MathematicalPhysics/DefocusingNLS/Spectrum/SpectralChainCoreC1.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/MathematicalPhysics/DefocusingNLS/Spectrum/SpectralChainCoreC1.lean) at commit 3344da5, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.DefocusingNLS`, with `open Set`):
--
--   ```lean
--   theorem spectralWeakChain_robin_C1_at_core (ell : ℕ) (R l : ℝ) (hR : 0 < R)
--       (hl : 0 < l) (hlR : l < R)
--       (w a : SpectralHarmonicWeight R) (u₀ u₁ : SpectralHarmonicPair ell R) (c ζ : ℂ)
--       (M M' : ℂ × ℂ →L[ℂ] ℂ × ℂ)
--       (hw : ContinuousOn w.density (Ioo 0 R)) (ha : ContinuousOn a.density (Ioo 0 R))
--       (hwc : ContinuousOn w.density (Icc l R)) (hac : ContinuousOn a.density (Icc l R))
--       (hpos : ∀ x ∈ Ioo 0 R, 0 < w.density x) (hposc : ∀ x ∈ Icc l R, 0 < w.density x)
--       (he : ∀ v : spectralHarmonicCoreSubspace ell R l,
--         spectralHarmonicPairComplexForm ell R w u₁ v=
--         inner ℂ (spectralLowerOrderOperator ell R hR
--           (spectralRadialWeightMultiplier R w) (spectralRadialWeightMultiplier R a) c ζ
--           (spectralFluxBoundary R (w.density R) (a.density R) M)
--           (spectralHarmonicObservation ell R hR u₁) +
--           spectralLowerOrderSlope ell R hR (spectralRadialWeightMultiplier R w)
--             (spectralFluxBoundarySlope R (w.density R) M')
--             (spectralHarmonicObservation ell R hR u₀)) v) :
--       ∃ f g : ℝ → ℂ, Continuous f ∧ Continuous g ∧
--         ContinuousOn (deriv f) (Icc l R) ∧ ContinuousOn (deriv g) (Icc l R) ∧
--         EqOn f (spectralHarmonicRepresentative ell R hR u₁.fst) (Icc l R) ∧
--         EqOn g (spectralHarmonicRepresentative ell R hR u₁.snd) (Icc l R) ∧
--         DifferentiableAt ℝ g l ∧
--         (deriv f R,deriv g R)=M (f R,g R) + M' (spectralHarmonicPairTraces ell R hR u₀)
--   ```
--
--   **Definitions.** The statement is written with `OAI.DefocusingNLS.SpectralAngularL2`, `OAI.DefocusingNLS.SpectralHarmonicEnergy`, `OAI.DefocusingNLS.SpectralHarmonicJet`, `OAI.DefocusingNLS.SpectralHarmonicPair`, `OAI.DefocusingNLS.SpectralRadialJetSpace`, `OAI.DefocusingNLS.SpectralRadialL2`, `OAI.DefocusingNLS.SpectralRadialObservationSpace`, `OAI.DefocusingNLS.radialPressureMeasure`, `OAI.DefocusingNLS.spectralAngularMeasure` and `OAI.DefocusingNLS.spectralHarmonicObservation` (definitions bundle `OAIQ533NLSB001` of this split); `OAI.DefocusingNLS.spectralFluxBoundary` and `OAI.DefocusingNLS.spectralFluxBoundarySlope` (definitions bundle `OAIQ533NLSB002` of this split); `OAI.DefocusingNLS.SpectralHarmonicWeight` (definitions bundle `OAIQ533NLSB004` of this split); `OAI.DefocusingNLS.spectralHarmonicCoreSubspace` and `OAI.DefocusingNLS.spectralHarmonicRepresentative` (definitions bundle `OAIQ533NLSB005` of this split); `OAI.DefocusingNLS.spectralHarmonicPairTraces`, `OAI.DefocusingNLS.spectralLowerOrderOperator` and `OAI.DefocusingNLS.spectralRadialWeightMultiplier` (definitions bundle `OAIQ533NLSB007` of this split); `OAI.DefocusingNLS.spectralHarmonicPairComplexForm` (definitions bundle `OAIQ533NLSB008` of this split); `OAI.DefocusingNLS.spectralLowerOrderSlope` (definitions bundle `OAIQ533NLSB010` of this split).
--
--   **Used by.** The proof of `OAI.DefocusingNLS.radialMatchedWeak_chain_physical_extension` of this split imports it.
-- source:
--   OpenAI, Stable self-similar blowup for a supercritical defocusing Schrödinger equation on the torus, OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 371; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Stable-Self-Similar-Blowup-for-a-Supercritical-Defocusing-Schrodinger-Equation-on-the-Torus-September-24-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/MathematicalPhysics/DefocusingNLS/Spectrum/SpectralChainCoreC1.lean (declaration OAI.DefocusingNLS.spectralWeakChain_robin_C1_at_core)

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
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
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.ContinuousMap.Bounded.Star
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Topology.UniformSpace.UniformConvergence
import Definitions.hex_d1.hex_a7.Def_OAIQ533NLSB010

section

attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

open Set
namespace DefocusingNLS

theorem spectralWeakChain_robin_C1_at_core (ell : ℕ) (R l : ℝ) (hR : 0 < R)
    (hl : 0 < l) (hlR : l < R)
    (w a : SpectralHarmonicWeight R) (u₀ u₁ : SpectralHarmonicPair ell R) (c ζ : ℂ)
    (M M' : ℂ × ℂ →L[ℂ] ℂ × ℂ)
    (hw : ContinuousOn w.density (Ioo 0 R)) (ha : ContinuousOn a.density (Ioo 0 R))
    (hwc : ContinuousOn w.density (Icc l R)) (hac : ContinuousOn a.density (Icc l R))
    (hpos : ∀ x ∈ Ioo 0 R, 0 < w.density x) (hposc : ∀ x ∈ Icc l R, 0 < w.density x)
    (he : ∀ v : spectralHarmonicCoreSubspace ell R l,
      spectralHarmonicPairComplexForm ell R w u₁ v=
      inner ℂ (spectralLowerOrderOperator ell R hR
        (spectralRadialWeightMultiplier R w) (spectralRadialWeightMultiplier R a) c ζ
        (spectralFluxBoundary R (w.density R) (a.density R) M)
        (spectralHarmonicObservation ell R hR u₁) +
        spectralLowerOrderSlope ell R hR (spectralRadialWeightMultiplier R w)
          (spectralFluxBoundarySlope R (w.density R) M')
          (spectralHarmonicObservation ell R hR u₀)) v) :
    ∃ f g : ℝ → ℂ, Continuous f ∧ Continuous g ∧
      ContinuousOn (deriv f) (Icc l R) ∧ ContinuousOn (deriv g) (Icc l R) ∧
      EqOn f (spectralHarmonicRepresentative ell R hR u₁.fst) (Icc l R) ∧
      EqOn g (spectralHarmonicRepresentative ell R hR u₁.snd) (Icc l R) ∧
      DifferentiableAt ℝ g l ∧
      (deriv f R,deriv g R)=M (f R,g R) + M' (spectralHarmonicPairTraces ell R hR u₀) := by
  sorry

end DefocusingNLS

end OAI
end
