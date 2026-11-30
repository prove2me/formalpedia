-- Prove2me | Theorems.hex_c4.hex_8b.Thm_GlobalTheory_log_theta_weight_size_le
-- name    : GlobalTheory.log_theta_weight_size_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:33:27.473806+00:00
-- url     : https://prove2.me/theorems/c48b2f9b-dcf9-4004-a45d-4df3c3d86043
-- title:
--   Global Theory: log theta weight size le
-- statement:
--   The Global Theory construction uses the log theta weight size le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogThetaWeightSizeLe.lean#L6-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogThetaWeightSizeLe.lean#L6-L49

import Mathlib
import Definitions.hex_e7.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogThetaWeightSizeLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Real
open GlobalTheory

theorem GlobalTheory.log_theta_weight_size_le (f r Lb S sz : ℝ) (hf : 1 ≤ f) (hr : 1 ≤ r) (hL : 1 ≤ Lb)
    (hlog : Real.log (f * r) ≤ Lb) (hS : ∃ N : ℕ, S = N) (hlogS : Real.log S ≤ 10 * Lb)
    (hsz0 : 0 ≤ sz) (hsz : sz ≤ (1 + r) * S + r * f * (4 * (f * r + 1) + 1)) :
    Real.log sz ≤ 20 * Lb := by sorry
