-- Prove2me | Theorems.hex_93.hex_f4.Thm_GlobalTheory_BigTop_Fun_exists_log_le_two_rpow
-- name    : GlobalTheory.BigTop.Fun.exists_log_le_two_rpow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:01:19.81648+00:00
-- url     : https://prove2.me/theorems/93f445d4-9744-5acf-bf39-15f2cf04e1fe
-- title:
--   Fun: exists log le two rpow
-- statement:
--   The Fun construction uses the exists log le two rpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ScalingFunctionBound.lean#L10-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ScalingFunctionBound.lean#L10-L16

import Mathlib
import Definitions.hex_b7.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwistedPlaceChoiceLiesOverPair
import Definitions.hex_a3.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScalingFunctionBound
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Asymptotics
open GlobalTheory GlobalTheory.BigTop GlobalTheory.BigTop.Fun

theorem GlobalTheory.BigTop.Fun.exists_log_le_two_rpow {eps : ℝ} (he : 0 < eps) : ∃ x0 : ℝ, ∀ y, x0 ≤ y → Real.log y ≤ 2 * y ^ eps := by sorry
