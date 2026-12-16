-- Prove2me | Theorems.hex_70.hex_57.Thm_GlobalTheory_T_fubini_study_log_le_log_norm
-- name    : GlobalTheory.T.fubini_study_log_le_log_norm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:50:34.53435+00:00
-- url     : https://prove2.me/theorems/7057c9c1-df9a-5aea-853b-487d6ed4c7d5
-- title:
--   T: fubini study log le log norm
-- statement:
--   The T construction uses the fubini study log le log norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/FubiniStudyLogLeLogNormStatement.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/FubiniStudyLogLeLogNormStatement.lean#L9-L11

import Mathlib
import Definitions.hex_9b.hex_62.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FubiniStudyLogLeLogNorm
import Definitions.hex_3c.hex_68.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IsScaleStable
import Definitions.hex_7b.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FubiniStudyLogLeLogNormStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Heights₂.Heights MeasureTheory MvPolynomial Matrix GlobalTheory.CompanionTheory.Ar.Short.Crofton
open scoped ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.fubini_study_log_le_log_norm : ∀ (n : ℕ) (h : HermNorm n) (u : Fin n → ℂ) (y : EuclideanSpace ℂ (Fin n)), y ≠ 0 →
  ∑ j, u j * h.pointOf y j ≠ 0 → fsLog h u (h.pointOf y) ≤ Real.log (h.norm u) := by sorry
