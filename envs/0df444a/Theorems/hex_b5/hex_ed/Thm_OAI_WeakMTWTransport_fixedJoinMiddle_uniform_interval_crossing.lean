-- Prove2me | Theorems.hex_b5.hex_ed.Thm_OAI_WeakMTWTransport_fixedJoinMiddle_uniform_interval_crossing
-- name    : OAI.WeakMTWTransport.fixedJoinMiddle_uniform_interval_crossing
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-10T18:53:14.359769+00:00
-- url     : https://prove2.me/theorems/b5ed3484-41e1-450c-a032-1ba132a20aee
-- title:
--   OAI.WeakMTWTransport.fixedJoinMiddle_uniform_interval_crossing: intermediate lemma from OpenAI, Uniform Bi-Holder Transport from Weak MTW (result family 360)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.WeakMTWTransport.uniform_biHolder_transport`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Uniform Bi-Holder Transport from Weak MTW (result family 360)*, OpenAI Math Release, September 25, 2026, result family 360, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.WeakMTWTransport.fixedJoinMiddle_uniform_interval_crossing` of [lean/OAI/Analysis/BiholderTransport/Regularity/UniformIntervalCrossing.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/BiholderTransport/Regularity/UniformIntervalCrossing.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.WeakMTWTransport`, with `open Set Filter Manifold Bundle`, `open scoped Topology ContDiff`):
--
--   ```lean
--   lemma fixedJoinMiddle_uniform_interval_crossing {h : ℝ} (hh : 0 < h) (hh1 : h < 1)
--       (Hsplit : ∀ x : M, ∀ p : TangentSpace 𝓘(ℝ,Model n) x, p∈minimizingVectors x →
--         h • p∈injectivityDomain x ∧
--         (1-h) • (sprayFlow h (⟨x,p⟩ : TangentBundle 𝓘(ℝ,Model n) M)).2∈
--           injectivityDomain (sprayFlow h (⟨x,p⟩ : TangentBundle 𝓘(ℝ,Model n) M)).1) :
--       ∃ c > 0, ∃ C > 0, ∀ᶠ z in 𝓝 ((1:ℝ),(1:ℝ)), h < z.1 → z.2 < 1 → z.1 ≤ z.2 →
--         ∀ x : M, ∀ p : TangentSpace 𝓘(ℝ,Model n) x, p∈minimizingVectors x →
--         ∀ k : TangentSpace 𝓘(ℝ,Model n) x,
--           c*(z.2-z.1)*‖k‖^2 ≤ fixedJoinMiddle x h z.1 p k k-fixedJoinMiddle x h z.2 p k k ∧
--           fixedJoinMiddle x h z.1 p k k-fixedJoinMiddle x h z.2 p k k ≤ C*(z.2-z.1)*‖k‖^2
--   ```
--
--   **Definitions.** The statement is written with `OAI.WeakMTWTransport.fixedJoinMiddle` and `OAI.WeakMTWTransport.minimizingVectors` (definitions bundle `OAIQ232A000` of this split); `OAI.WeakMTWTransport.sprayFlow` (definitions bundle `OAIQ232A013` of this split); `OAI.WeakMTWTransport.Model` and `OAI.WeakMTWTransport.injectivityDomain` (the published bundle `Def_BiholderTransport`).
--
--   **Used by.** The proofs of `OAI.WeakMTWTransport.exists_uniform_center_support_pullback` and `OAI.WeakMTWTransport.exists_uniform_true_center_gain` of this split import it.
-- source:
--   OpenAI, Uniform Bi-Holder Transport from Weak MTW (result family 360), OpenAI Math Release, September 25, 2026, https://github.com/openai/math (result family 360; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/Uniform-Bi-Holder-Transport-from-Weak-MTW-September-25-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Analysis/BiholderTransport/Regularity/UniformIntervalCrossing.lean (declaration OAI.WeakMTWTransport.fixedJoinMiddle_uniform_interval_crossing)

import Mathlib
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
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
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_5d.hex_4b.Def_BiholderTransport
import Definitions.hex_6f.hex_0d.Def_OAIQ232A013

section

attribute [-instance] _root_.Convexity.StdSimplex.instInhabited _root_.Convexity.StdSimplex.instNonempty _root_.Convexity.StdSimplex.instSubsingleton _root_.Convexity.StdSimplex.instUnique _root_.Convexity.StdSimplex.topologicalSpace
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

noncomputable section
open Set Filter Manifold Bundle
open scoped Topology ContDiff

namespace WeakMTWTransport
variable {n : ℕ} {M : Type*} [MetricSpace M] [CompactSpace M]
  [ChartedSpace (Model n) M] [IsManifold 𝓘(ℝ,Model n) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ,Model n) x)]
  [IsContMDiffRiemannianBundle 𝓘(ℝ,Model n) ∞ (Model n)
    (fun x : M => TangentSpace 𝓘(ℝ,Model n) x)]
  [IsRiemannianManifold 𝓘(ℝ,Model n) M]

lemma fixedJoinMiddle_uniform_interval_crossing {h : ℝ} (hh : 0 < h) (hh1 : h < 1)
    (Hsplit : ∀ x : M, ∀ p : TangentSpace 𝓘(ℝ,Model n) x, p∈minimizingVectors x →
      h • p∈injectivityDomain x ∧
      (1-h) • (sprayFlow h (⟨x,p⟩ : TangentBundle 𝓘(ℝ,Model n) M)).2∈
        injectivityDomain (sprayFlow h (⟨x,p⟩ : TangentBundle 𝓘(ℝ,Model n) M)).1) :
    ∃ c > 0, ∃ C > 0, ∀ᶠ z in 𝓝 ((1:ℝ),(1:ℝ)), h < z.1 → z.2 < 1 → z.1 ≤ z.2 →
      ∀ x : M, ∀ p : TangentSpace 𝓘(ℝ,Model n) x, p∈minimizingVectors x →
      ∀ k : TangentSpace 𝓘(ℝ,Model n) x,
        c*(z.2-z.1)*‖k‖^2 ≤ fixedJoinMiddle x h z.1 p k k-fixedJoinMiddle x h z.2 p k k ∧
        fixedJoinMiddle x h z.1 p k k-fixedJoinMiddle x h z.2 p k k ≤ C*(z.2-z.1)*‖k‖^2 := by
  sorry

end WeakMTWTransport

end

end OAI
end
