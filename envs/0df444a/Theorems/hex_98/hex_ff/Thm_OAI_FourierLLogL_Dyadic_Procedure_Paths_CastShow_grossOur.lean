-- Prove2me | Theorems.hex_98.hex_ff.Thm_OAI_FourierLLogL_Dyadic_Procedure_Paths_CastShow_grossOur
-- name    : OAI.FourierLLogL.Dyadic.Procedure.Paths.CastShow.grossOur
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-01T00:23:06.213385+00:00
-- url     : https://prove2.me/theorems/98ff54f3-d0a2-55f1-bb54-855d276fe795
-- title:
--   OAI.FourierLLogL.Dyadic.Procedure.Paths.CastShow.grossOur: intermediate lemma from OpenAI, Almost-everywhere Fourier convergence in L log L
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.FourierLLogL.paperMain`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Almost-everywhere Fourier convergence in L log L*, OpenAI Math Release, September 23, 2026, result family 75, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.FourierLLogL.Dyadic.Procedure.Paths.CastShow.grossOur` of [lean/OAI/Analysis/FourierLLogL/Assembly/Weighted.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Analysis/FourierLLogL/Assembly/Weighted.lean) at commit 3344da5, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.FourierLLogL.Dyadic.Procedure.Paths.CastShow`, with `open Function Set Filter`, `open scoped Topology BigOperators ComplexConjugate`, `open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread Capture Chart Snapshot`, `open scoped Classical`, `open Troupe`):
--
--   ```lean
--   lemma grossOur :
--       ∀ᶠ j : ℕ in atTop, ∀ M J : ℕ, 1000*((2:ℝ)^J) ≤ 2^M →
--         ∀ f : Grid M → ℝ, (∀ x, f x ≤ exp (height j)) →
--         let s := beginPlay f true
--         ∀ t : Play j M s, t.Follows J f → 1/Thermal.H j ≤ s.mass →
--           yieldA t ≤ s.mass*(10^221*height j)
--   ```
--
--   **Definitions.** The statement is written with `OAI.FourierLLogL.Dyadic.Grid`, `OAI.FourierLLogL.Compress.Params.height`, `OAI.FourierLLogL.Dyadic.Procedure.Play`, `OAI.FourierLLogL.Dyadic.Procedure.Scene`, `OAI.FourierLLogL.Dyadic.Thermal.H`, `OAI.FourierLLogL.Dyadic.Procedure.Play.Follows`, `OAI.FourierLLogL.Dyadic.Procedure.Scene.beginPlay`, `OAI.FourierLLogL.Dyadic.Procedure.Scene.mass` and `OAI.FourierLLogL.Dyadic.Procedure.Paths.CastShow.yieldA` (definitions bundle `OAIQ535FL000` of this split).
--
--   **Used by.** The proof of `OAI.FourierLLogL.Dyadic.gridProof` of this split imports it.
-- source:
--   OpenAI, Almost-everywhere Fourier convergence in L log L, OpenAI Math Release, September 23, 2026, https://github.com/openai/math (result family 75; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Almost-everywhere-Fourier-convergence-in-L-log-L-September-23-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Analysis/FourierLLogL/Assembly/Weighted.lean (declaration OAI.FourierLLogL.Dyadic.Procedure.Paths.CastShow.grossOur)

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Int.Star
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
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.Filter.AtTopBot.Interval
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
import Mathlib.Topology.Separation.CompletelyRegular
import Definitions.hex_16.hex_00.Def_OAIQ535FL000

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

open Function Set Filter
open scoped Topology BigOperators ComplexConjugate
noncomputable section

namespace OAI

namespace FourierLLogL.Dyadic.Procedure.Paths
open Law Node Real Period Compress.Params Thermal Fund Scene Fork Road Event Journal Wire Pulse Thread Capture Chart Snapshot
variable {M j J : ℕ} {s q : Scene M} {f : Grid M → ℝ}
open scoped Classical

namespace CastShow
open Troupe

lemma grossOur :
    ∀ᶠ j : ℕ in atTop, ∀ M J : ℕ, 1000*((2:ℝ)^J) ≤ 2^M →
      ∀ f : Grid M → ℝ, (∀ x, f x ≤ exp (height j)) →
      let s := beginPlay f true
      ∀ t : Play j M s, t.Follows J f → 1/Thermal.H j ≤ s.mass →
        yieldA t ≤ s.mass*(10^221*height j) := by
  sorry

end CastShow

end FourierLLogL.Dyadic.Procedure.Paths

end OAI
end
end
