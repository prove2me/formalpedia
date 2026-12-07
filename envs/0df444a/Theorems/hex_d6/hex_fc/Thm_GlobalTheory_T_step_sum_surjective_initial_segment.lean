-- Prove2me | Theorems.hex_d6.hex_fc.Thm_GlobalTheory_T_step_sum_surjective_initial_segment
-- name    : GlobalTheory.T.step_sum_surjective_initial_segment
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:10:39.993318+00:00
-- url     : https://prove2.me/theorems/d6fcfc26-16c8-5524-aab9-7d25133cec4e
-- title:
--   T: step sum surjective initial segment
-- statement:
--   The T construction uses the step sum surjective initial segment property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StepSumSurjectiveInitialSegmentStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/StepSumSurjectiveInitialSegmentStatement.lean#L9-L10

import Mathlib
import Definitions.hex_37.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StepSumSurjectiveInitialSegment
import Mathlib
import Definitions.hex_9f.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIdTorusEltOne
import Definitions.hex_61.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StepSumSurjectiveInitialSegmentStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.StdPar GlobalTheory.IdTorus
open GlobalTheory.Doubling (absE conjUnit)
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.step_sum_surjective_initial_segment : ∀ {r : ℕ} {S : Finset (Fin r)}, (∀ k ∈ S, ∀ i, i ≤ k → i ∈ S) → ∀ (v : Fin r → ℝ), (∀ i ∉ S, v i = 0) → ∃ u, stepSum S u = v := by sorry
