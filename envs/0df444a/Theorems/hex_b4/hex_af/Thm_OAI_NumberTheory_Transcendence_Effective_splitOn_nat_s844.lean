-- Prove2me | Theorems.hex_b4.hex_af.Thm_OAI_NumberTheory_Transcendence_Effective_splitOn_nat_s844
-- name    : OAI.NumberTheory.Transcendence.Effective.splitOn_nat_s844
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-16T18:04:12.840694+00:00
-- url     : https://prove2.me/theorems/b4afab08-ed50-52bc-b7ba-b69e5162557b
-- title:
--   OAI.NumberTheory.Transcendence.Effective.splitOn_nat_s844: intermediate lemma from OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.NumberTheory.Transcendence.Effective.splitOn_nat` of [lean/OAI/NumberTheory/Transcendence/Eff/DataOps.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Eff/DataOps.lean) at commit 0a7d702, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.NumberTheory.Transcendence.Effective`):
--
--   ```lean
--   theorem splitOn_nat_s844 :
--       Can ((@OAI.NumberTheory.Transcendence.Effective.eInput Nat OAI.NumberTheory.Transcendence.Effective.repNat fun (n : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll OAI.NumberTheory.Transcendence.Effective.ETask fun (A : OAI.NumberTheory.Transcendence.Effective.ETask) ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (OAI.NumberTheory.Transcendence.Effective.eCase (@OAI.NumberTheory.Transcendence.Effective.eAll (@Eq Nat n (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) fun (x : @Eq Nat n (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) ↦ A)) (OAI.NumberTheory.Transcendence.Effective.eArrow (OAI.NumberTheory.Transcendence.Effective.eCase (@OAI.NumberTheory.Transcendence.Effective.eInput Nat OAI.NumberTheory.Transcendence.Effective.repNat fun (k : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (@Eq Nat n (Nat.succ k)) fun (x : @Eq Nat n (Nat.succ k)) ↦ A)) (@OAI.NumberTheory.Transcendence.Effective.splitOnE Nat n A))))
--   ```
--
--   **Definitions.** The statement is written with `OAI.NumberTheory.Transcendence.Effective.Can`, `OAI.NumberTheory.Transcendence.Effective.ETask`, `OAI.NumberTheory.Transcendence.Effective.eAll`, `OAI.NumberTheory.Transcendence.Effective.eArrow`, `OAI.NumberTheory.Transcendence.Effective.eCase`, `OAI.NumberTheory.Transcendence.Effective.eInput`, `OAI.NumberTheory.Transcendence.Effective.repNat` and `OAI.NumberTheory.Transcendence.Effective.splitOnE` (definitions bundle `OAIQ844VE006` of this split).
--
--   **Used by.** The proof of `OAI.NumberTheory.EffectiveVojta.HerbrandSearch.eff_num_s844` of this split imports it.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Eff/DataOps.lean (declaration OAI.NumberTheory.Transcendence.Effective.splitOn_nat)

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
import Definitions.hex_3e.hex_a4.Def_OAIQ844VE006

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section

namespace OAI.NumberTheory.Transcendence.Effective

universe u v w

namespace Tactic

end Tactic

universe z

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem splitOn_nat_s844 :
    Can ((@OAI.NumberTheory.Transcendence.Effective.eInput Nat OAI.NumberTheory.Transcendence.Effective.repNat fun (n : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll OAI.NumberTheory.Transcendence.Effective.ETask fun (A : OAI.NumberTheory.Transcendence.Effective.ETask) ↦ OAI.NumberTheory.Transcendence.Effective.eArrow (OAI.NumberTheory.Transcendence.Effective.eCase (@OAI.NumberTheory.Transcendence.Effective.eAll (@Eq Nat n (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) fun (x : @Eq Nat n (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))) ↦ A)) (OAI.NumberTheory.Transcendence.Effective.eArrow (OAI.NumberTheory.Transcendence.Effective.eCase (@OAI.NumberTheory.Transcendence.Effective.eInput Nat OAI.NumberTheory.Transcendence.Effective.repNat fun (k : Nat) ↦ @OAI.NumberTheory.Transcendence.Effective.eAll (@Eq Nat n (Nat.succ k)) fun (x : @Eq Nat n (Nat.succ k)) ↦ A)) (@OAI.NumberTheory.Transcendence.Effective.splitOnE Nat n A)))) := by
  sorry

end OAI.NumberTheory.Transcendence.Effective
end
end
