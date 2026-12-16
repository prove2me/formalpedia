-- Prove2me | Theorems.hex_7d.hex_9a.Thm_OAI_NumberTheory_Transcendence_Tensor_Diagonal_BoundCore_le_of_zeros_s843
-- name    : OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.le_of_zeros_s843
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-15T23:50:30.190705+00:00
-- url     : https://prove2.me/theorems/7d9a9a63-d942-5dfe-831b-9ea450708bfb
-- title:
--   OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.le_of_zeros_s843: intermediate lemma from OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.NumberTheory.Vojta.truncated_height_inequality`, `OAI.NumberTheory.Vojta.height_bound_on_open` and `OAI.NumberTheory.Vojta.strong_bombieri_lang`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.le_of_zeros` of [lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/BoundCore.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/BoundCore.lean) at commit 0a7d702, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore`):
--
--   ```lean
--   theorem le_of_zeros_s843 (a b : G) :
--       v s (a.coef 0) ≤ v s (b.coef 0)
--   ```
--
--   **Definitions.** The statement is written with `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v` and `OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.coef` (definitions bundle `OAIQ843VT003` of this split).
--
--   **Used by.** The proofs of `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Small.fast_s843`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Cargo.test_step_s843`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.assemblyStep_s843`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.digits_sign_s843`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.verifier_fast_s843`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.charge_emits_s843`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.fast_s843`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.mix_fast_s843`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.obtain_stage_s843`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.emissions_guessed_s843`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.test_pass_s843` and `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.test_sorted_s843` of this split import it.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/BoundCore.lean (declaration OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.le_of_zeros)

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Nat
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
import Mathlib.Data.Nat.Log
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
import Definitions.hex_34.hex_d2.Def_OAIQ843VT003

section

attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore

noncomputable section

variable (s : Scale)

theorem le_of_zeros_s843 (a b : G) :
    v s (a.coef 0) ≤ v s (b.coef 0) := by
  sorry

end
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore
end
end
