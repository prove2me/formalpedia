-- Prove2me | Theorems.hex_49.hex_c0.Thm_OAI_NumberTheory_Beal_Edwards_ShortPair_box_q852
-- name    : OAI.NumberTheory.Beal.Edwards.ShortPair.box_q852
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-18T02:56:33.356906+00:00
-- url     : https://prove2.me/theorems/49c03a21-f53d-5e05-8968-5337457bb7b9
-- title:
--   OAI.NumberTheory.Beal.Edwards.ShortPair.box_q852: intermediate lemma from OpenAI, Beal's conjecture and primes of order three (openai/math family 385)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `Beal_Conjecture`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Beal's conjecture and primes of order three (openai/math family 385)*, OpenAI Math Release, December 14, 2026, result family 385, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.NumberTheory.Beal.Edwards.ShortPair.box` of [lean/OAI/NumberTheory/Beal/Edwards/Bounds.lean](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/Edwards/Bounds.lean) at commit d8a83e9, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.NumberTheory.Beal.Edwards.ShortPair`):
--
--   ```lean
--   lemma box_q852 {m n : ℝ} (hs : size (add (dil m P) (dil n Q)) ≤ 2^270) :
--       |m| < 26 ∧ |n| < 16
--   ```
--
--   **Definitions.** The statement is written with `OAI.NumberTheory.Beal.Edwards.Point`, `OAI.NumberTheory.Beal.Edwards.add` and `OAI.NumberTheory.Beal.Edwards.dil` (definitions bundle `OAIQ852BL001` of this split); `OAI.NumberTheory.Beal.Edwards.ShortPair` and `OAI.NumberTheory.Beal.Edwards.size` (definitions bundle `OAIQ852BL005` of this split).
--
--   **Used by.** The proof of `OAI.NumberTheory.Beal.Edwards.Good.last_q852` of this split imports it.
-- source:
--   OpenAI, Beal's conjecture and primes of order three (openai/math family 385), OpenAI Math Release, December 14, 2026, https://github.com/openai/math (result family 385; paper: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/385.md; Apache License 2.0); Lean: https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal/Edwards/Bounds.lean (declaration OAI.NumberTheory.Beal.Edwards.ShortPair.box)

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Algebra.Ring.Nat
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
import Mathlib.Data.Real.Basic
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
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_6f.hex_74.Def_OAIQ852BL005

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

set_option autoImplicit false

namespace OAI.NumberTheory.Beal.Edwards
noncomputable section

namespace ShortPair

variable {P Q : Point} (h : ShortPair P Q)
include h

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma box_q852 {m n : ℝ} (hs : size (add (dil m P) (dil n Q)) ≤ 2^270) :
    |m| < 26 ∧ |n| < 16 := by
  sorry

end ShortPair

end
end OAI.NumberTheory.Beal.Edwards
end
end
