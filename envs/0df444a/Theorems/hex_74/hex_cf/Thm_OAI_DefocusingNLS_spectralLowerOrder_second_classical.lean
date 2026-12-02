-- Prove2me | Theorems.hex_74.hex_cf.Thm_OAI_DefocusingNLS_spectralLowerOrder_second_classical
-- name    : OAI.DefocusingNLS.spectralLowerOrder_second_classical
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-01T06:41:33.915742+00:00
-- url     : https://prove2.me/theorems/74cf556b-ccc3-584d-bb59-c2d63fb968a3
-- title:
--   OAI.DefocusingNLS.spectralLowerOrder_second_classical: intermediate lemma from OpenAI, Stable self-similar blowup for a supercritical defocusing Schrödinger equation on the torus
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.DefocusingNLS.stable_blowup`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Stable self-similar blowup for a supercritical defocusing Schrödinger equation on the torus*, OpenAI Math Release, September 24, 2026, result family 371, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.DefocusingNLS.spectralLowerOrder_second_classical` of [lean/OAI/MathematicalPhysics/DefocusingNLS/Spectrum/SpectralClassicalTestForms.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/MathematicalPhysics/DefocusingNLS/Spectrum/SpectralClassicalTestForms.lean) at commit 3344da5, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.DefocusingNLS`, with `open Set MeasureTheory`, `open scoped SchwartzMap`):
--
--   ```lean
--   theorem spectralLowerOrder_second_classical (ell : ℕ) (R : ℝ) (hR : 0 < R)
--       (w a : SpectralHarmonicWeight R) (c ζ : ℂ) (B : ℂ × ℂ →L[ℂ] ℂ × ℂ)
--       (u : SpectralHarmonicPair ell R) (f g : ℝ → ℂ)
--       (hf : ∀ r ∈ Ioc 0 R, spectralHarmonicRepresentative ell R hR u.fst r=f r)
--       (hg : ∀ r ∈ Ioc 0 R, spectralHarmonicRepresentative ell R hR u.snd r=g r)
--       (φ : 𝓢(ℝ,ℂ)) :
--       inner ℂ (spectralSecondTest ell R φ)
--         (spectralLowerOrderOperator ell R hR (spectralRadialWeightMultiplier R w)
--           (spectralRadialWeightMultiplier R a) c ζ B (spectralHarmonicObservation ell R hR u))=
--         spectralClassicalRadialPairing R w.density g φ-
--         (c-ζ)*spectralClassicalRadialPairing R w.density f φ-
--         spectralClassicalRadialPairing R a.density f (deriv φ)+
--         star (φ R)*(B (f R,g R)).2
--   ```
--
--   **Definitions.** The statement is written with `OAI.DefocusingNLS.SpectralAngularL2`, `OAI.DefocusingNLS.SpectralHarmonicEnergy`, `OAI.DefocusingNLS.SpectralHarmonicJet`, `OAI.DefocusingNLS.SpectralHarmonicPair`, `OAI.DefocusingNLS.SpectralRadialJetSpace`, `OAI.DefocusingNLS.SpectralRadialL2`, `OAI.DefocusingNLS.SpectralRadialObservationSpace`, `OAI.DefocusingNLS.radialPressureMeasure`, `OAI.DefocusingNLS.spectralAngularMeasure` and `OAI.DefocusingNLS.spectralHarmonicObservation` (definitions bundle `OAIQ533NLSB001` of this split); `OAI.DefocusingNLS.SpectralHarmonicWeight` (definitions bundle `OAIQ533NLSB004` of this split); `OAI.DefocusingNLS.spectralHarmonicRepresentative` (definitions bundle `OAIQ533NLSB005` of this split); `OAI.DefocusingNLS.spectralLowerOrderOperator` and `OAI.DefocusingNLS.spectralRadialWeightMultiplier` (definitions bundle `OAIQ533NLSB007` of this split); `OAI.DefocusingNLS.spectralClassicalRadialPairing` and `OAI.DefocusingNLS.spectralSecondTest` (definitions bundle `OAIQ533NLSB010` of this split).
--
--   **Used by.** The proofs of `OAI.DefocusingNLS.radialMatchedClassical_pencil` and `OAI.DefocusingNLS.radialMatchedSource_second_test` of this split import it.
-- source:
--   OpenAI, Stable self-similar blowup for a supercritical defocusing Schrödinger equation on the torus, OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 371; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Stable-Self-Similar-Blowup-for-a-Supercritical-Defocusing-Schrodinger-Equation-on-the-Torus-September-24-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/MathematicalPhysics/DefocusingNLS/Spectrum/SpectralClassicalTestForms.lean (declaration OAI.DefocusingNLS.spectralLowerOrder_second_classical)

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.RealDeriv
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
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Operator.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecificLimits.Basic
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
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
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
import Mathlib.Topology.Algebra.LinearMapCompletion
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

open Set MeasureTheory
open scoped SchwartzMap
namespace DefocusingNLS

theorem spectralLowerOrder_second_classical (ell : ℕ) (R : ℝ) (hR : 0 < R)
    (w a : SpectralHarmonicWeight R) (c ζ : ℂ) (B : ℂ × ℂ →L[ℂ] ℂ × ℂ)
    (u : SpectralHarmonicPair ell R) (f g : ℝ → ℂ)
    (hf : ∀ r ∈ Ioc 0 R, spectralHarmonicRepresentative ell R hR u.fst r=f r)
    (hg : ∀ r ∈ Ioc 0 R, spectralHarmonicRepresentative ell R hR u.snd r=g r)
    (φ : 𝓢(ℝ,ℂ)) :
    inner ℂ (spectralSecondTest ell R φ)
      (spectralLowerOrderOperator ell R hR (spectralRadialWeightMultiplier R w)
        (spectralRadialWeightMultiplier R a) c ζ B (spectralHarmonicObservation ell R hR u))=
      spectralClassicalRadialPairing R w.density g φ-
      (c-ζ)*spectralClassicalRadialPairing R w.density f φ-
      spectralClassicalRadialPairing R a.density f (deriv φ)+
      star (φ R)*(B (f R,g R)).2 := by
  sorry

end DefocusingNLS

end OAI
end
