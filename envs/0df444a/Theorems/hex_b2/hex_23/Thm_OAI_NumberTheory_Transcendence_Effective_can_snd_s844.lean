-- Prove2me | Theorems.hex_b2.hex_23.Thm_OAI_NumberTheory_Transcendence_Effective_can_snd_s844
-- name    : OAI.NumberTheory.Transcendence.Effective.can_snd_s844
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-16T18:04:35.229645+00:00
-- url     : https://prove2.me/theorems/b2236185-0a45-56a6-9f80-f0b1c9bc4584
-- title:
--   OAI.NumberTheory.Transcendence.Effective.can_snd_s844: intermediate lemma from OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.NumberTheory.Transcendence.Effective.can_snd` of [lean/OAI/NumberTheory/Transcendence/Eff/Basic.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Eff/Basic.lean) at commit 0a7d702, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.NumberTheory.Transcendence.Effective`):
--
--   ```lean
--   theorem can_snd_s844 :
--       Can ((@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (Type v) fun (β : Type v) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (Prod α β → β) (@OAI.NumberTheory.Transcendence.Effective.repFun (Prod α β) (fun (self : Prod α β) ↦ β) (@OAI.NumberTheory.Transcendence.Effective.repProd α β inst inst_1) fun (x : Prod α β) ↦ inst_1) (@Prod.snd α β)))
--   ```
--
--   **Definitions.** The statement is written with `OAI.NumberTheory.Transcendence.Effective.Can`, `OAI.NumberTheory.Transcendence.Effective.ERep`, `OAI.NumberTheory.Transcendence.Effective.eAll`, `OAI.NumberTheory.Transcendence.Effective.getE` and `OAI.NumberTheory.Transcendence.Effective.repFun` (definitions bundle `OAIQ844VE006` of this split); `OAI.NumberTheory.Transcendence.Effective.repProd` (definitions bundle `OAIQ844VE028` of this split).
--
--   **Used by.** The proofs of `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.eff_goal_s844`, `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.eff_setBit_s844`, `OAI.NumberTheory.EffectiveVojta.prescribed_correct_s844`, `OAI.NumberTheory.EffectiveVojta.solve_correct_s844`, `OAI.NumberTheory.Transcendence.Effective.can_enum_cover_s844`, `OAI.NumberTheory.Transcendence.Effective.can_enum_sigma_index_s844`, `OAI.NumberTheory.Transcendence.Effective.can_enumerate_s844` and `OAI.NumberTheory.Transcendence.Effective.can_semi_exists_uniform_s844` of this split import it.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Eff/Basic.lean (declaration OAI.NumberTheory.Transcendence.Effective.can_snd)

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
import Mathlib.Computability.PartrecCode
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
import Definitions.hex_0c.hex_9c.Def_OAIQ844VE028

section

attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.Transcendence.Effective.repAddEquiv _root_.OAI.NumberTheory.Transcendence.Effective.repAddHom _root_.OAI.NumberTheory.Transcendence.Effective.repLinearMap _root_.OAI.NumberTheory.Transcendence.Effective.repRingEquiv _root_.OAI.NumberTheory.Transcendence.Effective.repRingHom
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

namespace OAI.NumberTheory.Transcendence.Effective

universe u v w

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem can_snd_s844 :
    Can ((@OAI.NumberTheory.Transcendence.Effective.eAll (Type u) fun (α : Type u) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (Type v) fun (β : Type v) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep α) fun [inst : OAI.NumberTheory.Transcendence.Effective.ERep α] ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (OAI.NumberTheory.Transcendence.Effective.ERep β) fun [inst_1 : OAI.NumberTheory.Transcendence.Effective.ERep β] ↦ @OAI.NumberTheory.Transcendence.Effective.getE (Prod α β → β) (@OAI.NumberTheory.Transcendence.Effective.repFun (Prod α β) (fun (self : Prod α β) ↦ β) (@OAI.NumberTheory.Transcendence.Effective.repProd α β inst inst_1) fun (x : Prod α β) ↦ inst_1) (@Prod.snd α β))) := by
  sorry

universe z

end OAI.NumberTheory.Transcendence.Effective

end
end
