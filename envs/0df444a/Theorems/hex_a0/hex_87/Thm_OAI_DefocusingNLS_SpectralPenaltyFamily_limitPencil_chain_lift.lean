-- Prove2me | Theorems.hex_a0.hex_87.Thm_OAI_DefocusingNLS_SpectralPenaltyFamily_limitPencil_chain_lift
-- name    : OAI.DefocusingNLS.SpectralPenaltyFamily.limitPencil_chain_lift
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-01T06:42:25.469989+00:00
-- url     : https://prove2.me/theorems/a087d9da-7b2f-5ed6-8567-dfc8ec323067
-- title:
--   OAI.DefocusingNLS.SpectralPenaltyFamily.limitPencil_chain_lift: intermediate lemma from OpenAI, Stable self-similar blowup for a supercritical defocusing Schrödinger equation on the torus
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.DefocusingNLS.stable_blowup`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Stable self-similar blowup for a supercritical defocusing Schrödinger equation on the torus*, OpenAI Math Release, September 24, 2026, result family 371, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.DefocusingNLS.SpectralPenaltyFamily.limitPencil_chain_lift` of [lean/OAI/MathematicalPhysics/DefocusingNLS/Spectrum/SpectralCompactChainLift.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/MathematicalPhysics/DefocusingNLS/Spectrum/SpectralCompactChainLift.lean) at commit 3344da5, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.DefocusingNLS.SpectralPenaltyFamily`):
--
--   ```lean
--   theorem limitPencil_chain_lift (s : SpectralPenaltyFamily R l) (ell : ℕ)
--       (hl : 0 < l) (hlR : l < R)
--       (K D : SpectralRadialObservationSpace R →L[ℂ] SpectralHarmonicPair ell R)
--       (z₀ z₁ : SpectralRadialObservationSpace R)
--       (h₀ : s.limitPencil ell hl hlR K z₀ = z₀)
--       (h₁ : z₁ - s.limitPencil ell hl hlR K z₁ = s.limitPencil ell hl hlR D z₀) :
--       ∃ u₀ u₁ : SpectralHarmonicPair ell R,
--         u₀ ∈ spectralHarmonicCoreSubspace ell R l ∧
--         u₁ ∈ spectralHarmonicCoreSubspace ell R l ∧
--         spectralHarmonicObservation ell R (hl.trans hlR) u₀ = z₀ ∧
--         spectralHarmonicObservation ell R (hl.trans hlR) u₁ = z₁ ∧
--         (∀ v : SpectralHarmonicCore ell R l,
--           spectralHarmonicPairComplexForm ell R s.limitWeight u₀ v = inner ℂ (K z₀) v) ∧
--         ∀ v : SpectralHarmonicCore ell R l,
--           spectralHarmonicPairComplexForm ell R s.limitWeight u₁ v = inner ℂ (K z₁ + D z₀) v
--   ```
--
--   **Definitions.** The statement is written with `OAI.DefocusingNLS.SpectralAngularL2`, `OAI.DefocusingNLS.SpectralHarmonicEnergy`, `OAI.DefocusingNLS.SpectralHarmonicJet`, `OAI.DefocusingNLS.SpectralHarmonicPair`, `OAI.DefocusingNLS.SpectralRadialJetSpace`, `OAI.DefocusingNLS.SpectralRadialL2`, `OAI.DefocusingNLS.SpectralRadialObservationSpace`, `OAI.DefocusingNLS.radialPressureMeasure`, `OAI.DefocusingNLS.spectralAngularMeasure` and `OAI.DefocusingNLS.spectralHarmonicObservation` (definitions bundle `OAIQ533NLSB001` of this split); `OAI.DefocusingNLS.SpectralPenaltyFamily` (definitions bundle `OAIQ533NLSB004` of this split); `OAI.DefocusingNLS.SpectralHarmonicCore` and `OAI.DefocusingNLS.spectralHarmonicCoreSubspace` (definitions bundle `OAIQ533NLSB005` of this split); `OAI.DefocusingNLS.spectralHarmonicPairComplexForm` (definitions bundle `OAIQ533NLSB008` of this split); `OAI.DefocusingNLS.SpectralPenaltyFamily.limitPencil` (definitions bundle `OAIQ533NLSB011` of this split).
--
--   **Used by.** The proof of `OAI.DefocusingNLS.radialMatchedFreePencil_chain_lift` of this split imports it.
-- source:
--   OpenAI, Stable self-similar blowup for a supercritical defocusing Schrödinger equation on the torus, OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 371; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Stable-Self-Similar-Blowup-for-a-Supercritical-Defocusing-Schrodinger-Equation-on-the-Torus-September-24-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/MathematicalPhysics/DefocusingNLS/Spectrum/SpectralCompactChainLift.lean (declaration OAI.DefocusingNLS.SpectralPenaltyFamily.limitPencil_chain_lift)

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
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Analysis.Normed.Operator.NormedSpace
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
import Definitions.hex_d6.hex_66.Def_OAIQ533NLSB011

section

attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.projectionRangeEnd_isTopologicalRing
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

namespace DefocusingNLS.SpectralPenaltyFamily
variable {R l : ℝ}

theorem limitPencil_chain_lift (s : SpectralPenaltyFamily R l) (ell : ℕ)
    (hl : 0 < l) (hlR : l < R)
    (K D : SpectralRadialObservationSpace R →L[ℂ] SpectralHarmonicPair ell R)
    (z₀ z₁ : SpectralRadialObservationSpace R)
    (h₀ : s.limitPencil ell hl hlR K z₀ = z₀)
    (h₁ : z₁ - s.limitPencil ell hl hlR K z₁ = s.limitPencil ell hl hlR D z₀) :
    ∃ u₀ u₁ : SpectralHarmonicPair ell R,
      u₀ ∈ spectralHarmonicCoreSubspace ell R l ∧
      u₁ ∈ spectralHarmonicCoreSubspace ell R l ∧
      spectralHarmonicObservation ell R (hl.trans hlR) u₀ = z₀ ∧
      spectralHarmonicObservation ell R (hl.trans hlR) u₁ = z₁ ∧
      (∀ v : SpectralHarmonicCore ell R l,
        spectralHarmonicPairComplexForm ell R s.limitWeight u₀ v = inner ℂ (K z₀) v) ∧
      ∀ v : SpectralHarmonicCore ell R l,
        spectralHarmonicPairComplexForm ell R s.limitWeight u₁ v = inner ℂ (K z₁ + D z₀) v := by
  sorry

end DefocusingNLS.SpectralPenaltyFamily

end OAI
end
