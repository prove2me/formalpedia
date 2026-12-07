-- Prove2me | Theorems.hex_a9.hex_92.Thm_GlobalTheory_SchrGrowth_norm_phase_le
-- name    : GlobalTheory.SchrGrowth.norm_phase_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:57:47.320646+00:00
-- url     : https://prove2.me/theorems/a99211e5-ddc6-5d08-b18f-cf22f63d9782
-- title:
--   Schr Growth: norm phase le
-- statement:
--   The Schr Growth construction uses the norm phase le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerTranslationSeminormBound.lean#L61-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchrodingerTranslationSeminormBound.lean#L61-L70

import Mathlib
import Definitions.hex_a6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPairingStdP
import Definitions.hex_f0.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerTranslationSeminormBound
import Theorems.hex_73.hex_27.Thm_GlobalTheory_Orb_IsGroupCoord_pi
import Theorems.hex_c3.hex_de.Thm_GlobalTheory_RatRow_phase

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped SchwartzMap ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SchrGrowth
open GlobalTheory.ArchUniq
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
variable [FiniteDimensional ℝ V]

theorem GlobalTheory.SchrGrowth.norm_phase_le {P : V → V → ℝ} (h : IsPairing P) (b : V) :
    ‖phase h b‖ ≤ 2 * Real.pi * ‖pairCLM h‖ * ‖b‖ := by sorry
