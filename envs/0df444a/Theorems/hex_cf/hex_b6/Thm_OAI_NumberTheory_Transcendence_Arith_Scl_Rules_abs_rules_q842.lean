-- Prove2me | Theorems.hex_cf.hex_b6.Thm_OAI_NumberTheory_Transcendence_Arith_Scl_Rules_abs_rules_q842
-- name    : OAI.NumberTheory.Transcendence.Arith.Scl.Rules.abs_rules_q842
-- status  : Proved
-- author  : @dbenbenn
-- created : 2026-12-16T01:24:59.529423+00:00
-- url     : https://prove2.me/theorems/cfb6c096-5bba-512e-a79a-7f0d697b2428
-- title:
--   OAI.NumberTheory.Transcendence.Arith.Scl.Rules.abs_rules_q842: intermediate lemma from OpenAI, The abc conjecture
-- statement:
--   An intermediate lemma of the split of OpenAI's proof of `OAI.NumberTheory.ABC.Effective.log_radical_bound`, `OAI.NumberTheory.ABC.Effective.explicit_abc_bound`, `OAI.NumberTheory.ABC.Effective.strict_cutoff`, `OAI.NumberTheory.ABC.Effective.optimal_multiplier`, `OAI.NumberTheory.ABC.Effective.primrec_maximizers` and `OAI.NumberTheory.ABC.Effective.primrec_optimum`, carved from OpenAI's openai/math development for this platform. The statement and its proof are OpenAI's (OpenAI, *The abc conjecture*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math), Apache License 2.0); in Lean it is the declaration `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.abs_rules` of [lean/OAI/NumberTheory/Transcendence/Arith/Scl/Rules.lean](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Scl/Rules.lean) at commit 0a7d702, ported to Lean 4.33.1 and Mathlib 0df444a.
--
--   **The statement**, as published (namespace `OAI.NumberTheory.Transcendence.Arith.Scl.Rules`):
--
--   ```lean
--   theorem abs_rules_q842 (b : Bool) (x : ℝ) :
--       0 ≤ |x| ∧ x ≤ |x| ∧ (-ₗ x) ≤ |x| ∧
--       (0 ≤ x → |x| = x) ∧ (x ≤ 0 → |x| = -ₗ x) ∧
--       L b |x| = L b x
--   ```
--
--   **Definitions.** The statement is written with `OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg` and `OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L` (definitions bundle `OAIQ842AE000` of this split).
--
--   **Used by.** The proofs of `OAI.NumberTheory.ABC.Effective.Fold.Pad.affordable_q842`, `OAI.NumberTheory.ABC.Effective.Fold.Pad.fits_node_q842`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_7368_q842`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_7370_q842`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_7732_q842`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8182_q842`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_8622_q842`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_9113_q842`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_9114_q842`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_9116_q842`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_9168_q842`, `OAI.NumberTheory.ABC.Effective.Fold.ec83087_5791_1_9193_q842` and `OAI.NumberTheory.ABC.Effective.Fold.letter_q842` of this split import it.
-- source:
--   OpenAI, The abc conjecture, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/paper.pdf; Apache License 2.0); Lean: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Scl/Rules.lean (declaration OAI.NumberTheory.Transcendence.Arith.Scl.Rules.abs_rules)

import Lean
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Base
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
import Definitions.hex_7b.hex_fd.Def_OAIQ842AE000

section

set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Scl.Rules

variable {b : Bool} {x y : ℝ}

local prefix:75 "-ₗ " => RealTerm.neg

section

theorem abs_rules_q842 (b : Bool) (x : ℝ) :
    0 ≤ |x| ∧ x ≤ |x| ∧ (-ₗ x) ≤ |x| ∧
    (0 ≤ x → |x| = x) ∧ (x ≤ 0 → |x| = -ₗ x) ∧
    L b |x| = L b x := by
  sorry

end
end OAI.NumberTheory.Transcendence.Arith.Scl.Rules
end

end
