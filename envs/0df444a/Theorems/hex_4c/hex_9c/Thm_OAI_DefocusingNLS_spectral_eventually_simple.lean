-- Prove2me | Theorems.hex_4c.hex_9c.Thm_OAI_DefocusingNLS_spectral_eventually_simple
-- name    : OAI.DefocusingNLS.spectral_eventually_simple
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-01T04:53:08.931407+00:00
-- url     : https://prove2.me/theorems/4c9cdb14-af61-5497-abc3-6fd8da190e70
-- title:
--   OAI.DefocusingNLS.spectral_eventually_simple: intermediate lemma from OpenAI, Stable self-similar blowup for a supercritical defocusing Schrödinger equation on the torus
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.DefocusingNLS.stable_blowup`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Stable self-similar blowup for a supercritical defocusing Schrödinger equation on the torus*, OpenAI Math Release, September 24, 2026, result family 371, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.DefocusingNLS.spectral_eventually_simple` of [lean/OAI/MathematicalPhysics/DefocusingNLS/Spectrum/SpectralEventualSimple.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/MathematicalPhysics/DefocusingNLS/Spectrum/SpectralEventualSimple.lean) at commit 3344da5, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.DefocusingNLS`, with `open Set Filter Topology`):
--
--   ```lean
--   theorem spectral_eventually_simple
--       (F : ℕ → ℂ → E →L[ℂ] E) (f : ℂ → E →L[ℂ] E)
--       (U : Set ℂ) (hU : IsOpen U)
--       (hF : TendstoLocallyUniformlyOn F f atTop U)
--       (hd : ∀ᶠ n in atTop, DifferentiableOn ℂ (F n) U)
--       (z : ℂ) (hz : z ∈ U) (hcompact : IsCompactOperator (f z))
--       (x : ℕ → ℂ) (hx : Tendsto x atTop (𝓝 z))
--       (hker : ∀ u₀ : E, u₀ ≠ 0 → f z u₀=u₀ →
--         ∀ w : E, f z w=w → ∃ a : ℂ, w=a • u₀)
--       (hno : ∀ u₀ : E, u₀ ≠ 0 → f z u₀=u₀ →
--         ∀ w : E, w-f z w ≠ deriv f z u₀) :
--       ∀ᶠ n in atTop,
--         (∀ u v : E, F n (x n) u=u → u ≠ 0 → F n (x n) v=v → ∃ a : ℂ, v=a • u) ∧
--         (∀ u v : E, F n (x n) u=u → u ≠ 0 →
--           v-F n (x n) v ≠ deriv (F n) (x n) u)
--   ```
--
--   **Used by.** The proof of `OAI.DefocusingNLS.radialMatchedCanonicalPencil_eventually_simple` of this split imports it.
-- source:
--   OpenAI, Stable self-similar blowup for a supercritical defocusing Schrödinger equation on the torus, OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 371; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Stable-Self-Similar-Blowup-for-a-Supercritical-Defocusing-Schrodinger-Equation-on-the-Torus-September-24-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/MathematicalPhysics/DefocusingNLS/Spectrum/SpectralEventualSimple.lean (declaration OAI.DefocusingNLS.spectral_eventually_simple)

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.Analysis.Normed.Operator.NormedSpace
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
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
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
import Mathlib.Topology.Sequences

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

open Set Filter Topology
namespace DefocusingNLS
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

theorem spectral_eventually_simple
    (F : ℕ → ℂ → E →L[ℂ] E) (f : ℂ → E →L[ℂ] E)
    (U : Set ℂ) (hU : IsOpen U)
    (hF : TendstoLocallyUniformlyOn F f atTop U)
    (hd : ∀ᶠ n in atTop, DifferentiableOn ℂ (F n) U)
    (z : ℂ) (hz : z ∈ U) (hcompact : IsCompactOperator (f z))
    (x : ℕ → ℂ) (hx : Tendsto x atTop (𝓝 z))
    (hker : ∀ u₀ : E, u₀ ≠ 0 → f z u₀=u₀ →
      ∀ w : E, f z w=w → ∃ a : ℂ, w=a • u₀)
    (hno : ∀ u₀ : E, u₀ ≠ 0 → f z u₀=u₀ →
      ∀ w : E, w-f z w ≠ deriv f z u₀) :
    ∀ᶠ n in atTop,
      (∀ u v : E, F n (x n) u=u → u ≠ 0 → F n (x n) v=v → ∃ a : ℂ, v=a • u) ∧
      (∀ u v : E, F n (x n) u=u → u ≠ 0 →
        v-F n (x n) v ≠ deriv (F n) (x n) u) := by
  sorry

end DefocusingNLS

end OAI
end
