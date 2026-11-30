-- Prove2me | Theorems.hex_59.hex_e0.Thm_GlobalTheory_NormSum_Minor_sum_norm_sq_eq
-- name    : GlobalTheory.NormSum.Minor.sum_norm_sq_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T01:02:29.417892+00:00
-- url     : https://prove2.me/theorems/59e0687c-97d0-5666-a86a-e06d74ed7eb5
-- title:
--   Minor: sum norm sq eq
-- statement:
--   The Minor construction uses the sum norm sq eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ApplyAtOriginMinorProductLinear.lean#L59-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ApplyAtOriginMinorProductLinear.lean#L59-L73

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_3c.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CardToMultisetEqDegree
import Definitions.hex_7d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_DifferentiablePolyDeriv
import Definitions.hex_7c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_MulConjTransposeEqOneOfOrthonormal
import Definitions.hex_62.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ApplyAtOriginMinorProductLinear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.NormSum GlobalTheory.NormSum.Minor
open ReciprocityTheory.ChartRestriction.G Matrix

theorem GlobalTheory.NormSum.Minor.sum_norm_sq_eq {ι : Type*} [Fintype ι] (K : ι → ι → ℂ)
    (hK : ∀ i j, ∑ t, K i t * star (K j t) = if i = j then 1 else 0) (v : ι → ℂ) :
    ∑ t, ‖∑ i, K i t * v i‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by sorry
