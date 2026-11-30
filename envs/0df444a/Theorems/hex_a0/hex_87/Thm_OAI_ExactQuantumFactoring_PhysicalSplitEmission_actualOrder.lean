-- Prove2me | Theorems.hex_a0.hex_87.Thm_OAI_ExactQuantumFactoring_PhysicalSplitEmission_actualOrder
-- name    : OAI.ExactQuantumFactoring.PhysicalSplitEmission.actualOrder
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-11-10T17:14:40.416538+00:00
-- url     : https://prove2.me/theorems/a0870757-9f05-44cf-ab54-4f53085b8866
-- title:
--   OAI.ExactQuantumFactoring.PhysicalSplitEmission.actualOrder: intermediate lemma from OpenAI, Exact quantum factoring over a fixed finite gate set (result family 279)
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.ExactQuantumFactoring.exact_quantum_factoring`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Exact quantum factoring over a fixed finite gate set (result family 279)*, OpenAI Math Release, September 25, 2026, result family 279, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.ExactQuantumFactoring.PhysicalSplitEmission.actualOrder` of [lean/OAI/Computability/QuantumFactoring/PhysicalSplitDecoderEmission.lean](https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Computability/QuantumFactoring/PhysicalSplitDecoderEmission.lean) at commit 7ef5c0c, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.ExactQuantumFactoring.PhysicalSplitEmission`, with `open BitStackProgram BitStackProgram.Emits NetworkEmission`):
--
--   ```lean
--   lemma actualOrder (hn : Emits ea unaryCode n) (i : ∀x,Fin ((n x)^5))
--       (hi : Emits ea Nat.bits (fun x=>(i x).val)) : NetEmits ea (fun x=>FixedSplit.actualOrderNet (i x))
--   ```
--
--   **Definitions.** The statement is written with `OAI.ExactQuantumFactoring.BitStackProgram.unaryCode` (definitions bundle `OAIQ222A000` of this split); `OAI.ExactQuantumFactoring.Completion.transitionWidth` (definitions bundle `OAIQ222A001` of this split); `OAI.ExactQuantumFactoring.BitStackProgram.Emits` and `OAI.ExactQuantumFactoring.NetworkEmission.NetEmits` (definitions bundle `OAIQ222A003` of this split); `OAI.ExactQuantumFactoring.FixedSplit.actualOrderNet` and `OAI.ExactQuantumFactoring.FixedSplit.width` (definitions bundle `OAIQ222A004` of this split).
--
--   **Used by.** The proof of `OAI.ExactQuantumFactoring.PhysicalNodeEmission.update` of this split imports it.
-- source:
--   OpenAI, Exact quantum factoring over a fixed finite gate set (result family 279), OpenAI Math Release, September 25, 2026, https://github.com/openai/math (result family 279; paper: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/preprints/Exact-quantum-factoring-over-a-fixed-finite-gate-set-September-25-2026/main.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/7ef5c0cc5ca4b0e072b7a050fca09ab24bc6fa3a/lean/OAI/Computability/QuantumFactoring/PhysicalSplitDecoderEmission.lean (declaration OAI.ExactQuantumFactoring.PhysicalSplitEmission.actualOrder)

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
import Definitions.hex_7c.hex_16.Def_OAIQ222A004

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

section
namespace ExactQuantumFactoring.PhysicalSplitEmission
open BitStackProgram BitStackProgram.Emits NetworkEmission
variable {α : Type} {ea : α→List Bool} {n : α→ℕ}
lemma actualOrder (hn : Emits ea unaryCode n) (i : ∀x,Fin ((n x)^5))
    (hi : Emits ea Nat.bits (fun x=>(i x).val)) : NetEmits ea (fun x=>FixedSplit.actualOrderNet (i x)):= by
  sorry
end ExactQuantumFactoring.PhysicalSplitEmission

end

end OAI
end
