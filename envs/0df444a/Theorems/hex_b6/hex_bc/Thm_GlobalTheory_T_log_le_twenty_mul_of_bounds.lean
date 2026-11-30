-- Prove2me | Theorems.hex_b6.hex_bc.Thm_GlobalTheory_T_log_le_twenty_mul_of_bounds
-- name    : GlobalTheory.T.log_le_twenty_mul_of_bounds
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:31:06.980531+00:00
-- url     : https://prove2.me/theorems/b6bc68be-dec3-4cee-b9e3-9e69f4b99323
-- title:
--   T: log le twenty mul of bounds
-- statement:
--   The T construction uses the log le twenty mul of bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogThetaWeightSizeLeStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogThetaWeightSizeLeStatement.lean#L5-L6

import Mathlib
import Definitions.hex_e7.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogThetaWeightSizeLe
import Definitions.hex_6d.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogThetaWeightSizeLeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Real
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.log_le_twenty_mul_of_bounds : ∀ (f r Lb S sz : ℝ), 1 ≤ f → 1 ≤ r → 1 ≤ Lb → Real.log (f * r) ≤ Lb → (∃ N : ℕ, S = N) → Real.log S ≤ 10 * Lb → 0 ≤ sz → sz ≤ (1 + r) * S + r * f * (4 * (f * r + 1) + 1) → Real.log sz ≤ 20 * Lb := by sorry
