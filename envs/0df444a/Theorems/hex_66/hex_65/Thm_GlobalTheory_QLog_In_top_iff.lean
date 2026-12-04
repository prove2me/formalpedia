-- Prove2me | Theorems.hex_66.hex_65.Thm_GlobalTheory_QLog_In_top_iff
-- name    : GlobalTheory.QLog.In.top_iff
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T20:59:57.584627+00:00
-- url     : https://prove2.me/theorems/666564fa-6022-5500-8b0c-22173a3560c7
-- title:
--   In: top iff
-- statement:
--   The In construction uses the top iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/EqZeroOfForallPowDvd.lean#L99-L109
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/EqZeroOfForallPowDvd.lean#L99-L109

import Mathlib
import Definitions.hex_fd.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GhostFrobenius
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries TensorProduct
open GlobalTheory GlobalTheory.QLog
open GlobalTheory.Katz GlobalTheory.PDivGroup GlobalTheory.Sandwich
variable (p : ℕ) {B O : Type} (Q : Type) [CommRing B] [CommRing Q] [CommRing O] [Algebra B Q]
variable {Q} {σ : Type} {d : ℕ}
variable {p} {θ : B →+* O}

theorem GlobalTheory.QLog.In.top_iff {f : MvPowerSeries σ Q} :
    In (⊤ : Ideal B) f ↔ ∃ s : MvPowerSeries σ B, map (algebraMap B Q) s = f := by sorry
