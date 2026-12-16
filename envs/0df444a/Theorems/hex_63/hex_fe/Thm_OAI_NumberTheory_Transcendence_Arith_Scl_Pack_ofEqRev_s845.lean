-- Prove2me | Theorems.hex_63.hex_fe.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Pack_ofEqRev_s845
-- name    : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-16T06:00:03.786124+00:00
-- url     : https://prove2.me/theorems/63fe082f-5841-559b-823d-8cb551bed039
-- title:
--   OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev_s845: intermediate lemma from OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.NumberTheory.Vojta.Unbounded.relative_truncated_height_inequality`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev` of [lean/OAI/NumberTheory/Transcendence/Arith/Scl/Pack.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Scl/Pack.lean) at commit 0a7d702, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.NumberTheory.Transcendence.Arith.Scl.Pack`, with `open RealTerm`):
--
--   ```lean
--   theorem ofEqRev_s845 (p : y = x) : Pass e (Nat.add k l) false
--   ```
--
--   **Definitions.** The statement is written with `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass`, `OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word` and `OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg` (definitions bundle `OAIQ845VU002` of this split).
--
--   **Used by.** The proofs of `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.Modest.sub_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.clearDen_norm_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_5534_1_469_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7219_1_505_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7285_1_792_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7413_1_141_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.ec98938_7413_1_145_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.encode_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.encoded_of_quotient_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.of_params_s845`, `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Encoding.quotient_s845` and `ec65329_3861_1_285_s845` of this split import it.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Scl/Pack.lean (declaration OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev)

import Lean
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
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_37.hex_00.Def_OAIQ845VU002

section

attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI.NumberTheory.Transcendence.Arith.Scl

namespace Pack
open RealTerm

variable {b c : Nat}

section
variable (e : Env)

section
variable (x y : ℝ) (k l : Nat) (h : Word e (RealTerm.neg x) k) (g : Word e y l)
include h g

theorem ofEqRev_s845 (p : y = x) : Pass e (Nat.add k l) false := by
  sorry

end

end

end Pack

end OAI.NumberTheory.Transcendence.Arith.Scl
end
