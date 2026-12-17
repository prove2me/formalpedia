-- Prove2me | Theorems.hex_9c.hex_37.Thm_GlobalTheory_TChart_isComplAt_intCast_rat
-- name    : GlobalTheory.TChart.isComplAt_intCast_rat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:42:48.774629+00:00
-- url     : https://prove2.me/theorems/9c370849-d768-50cb-8725-f15537c058f0
-- title:
--   TChart: is Compl At int Cast rat
-- statement:
--   The TChart construction uses the is Compl At int Cast rat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotIsComplAtPowerSeriesC.lean#L30-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/NotIsComplAtPowerSeriesC.lean#L30-L44

import Mathlib
import Definitions.hex_ea.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GalRigidOfSurjective
import Definitions.hex_9e.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotIsComplAtPowerSeriesC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsLocalRing
open GlobalTheory GlobalTheory.TChart
variable {o : Type} [CommRing o] {ζ : o} {g n : ℕ} {φ : GlobalTheory.LocM.InvFun ℤ}

theorem GlobalTheory.TChart.isComplAt_intCast_rat : IsComplAt (Int.castRingHom ℚ) := by sorry
