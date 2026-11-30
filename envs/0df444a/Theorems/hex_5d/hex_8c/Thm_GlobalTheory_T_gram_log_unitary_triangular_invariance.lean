-- Prove2me | Theorems.hex_5d.hex_8c.Thm_GlobalTheory_T_gram_log_unitary_triangular_invariance
-- name    : GlobalTheory.T.gram_log_unitary_triangular_invariance
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:00:59.8245+00:00
-- url     : https://prove2.me/theorems/5d8c0d9a-9018-462f-914a-5cfe7957e39d
-- title:
--   T: gram log unitary triangular invariance
-- statement:
--   The T construction uses the gram log unitary triangular invariance property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LogDetComparableGramBoundStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LogDetComparableGramBoundStatement.lean#L7-L8

import Mathlib
import Definitions.hex_bd.hex_42.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogDetComparableGramBound
import Definitions.hex_4b.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_InFlagDomainOne
import Definitions.hex_f8.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogDetComparableGramBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.CompanionTheory.Ar.PB
open scoped ComplexOrder
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.gram_log_unitary_triangular_invariance : ∀ (N : ℕ) (hd : Fin N → ℝ) (k : ℕ) (g u b : Matrix (Fin N) (Fin N) ℂ), (gramOf hd u = diagonal (fun i => ((hd i : ℝ) : ℂ)) → gramLog hd k (u * g) = gramLog hd k g) ∧ (b.BlockTriangular id → IsUnit b.det → (gramHead hd k g).det ≠ 0 → gramLog hd k (g * b) = gramLog hd k g + ∑ a : Fin N, if (a : ℕ) < k then Real.log ‖b a a‖ else 0) := by sorry
