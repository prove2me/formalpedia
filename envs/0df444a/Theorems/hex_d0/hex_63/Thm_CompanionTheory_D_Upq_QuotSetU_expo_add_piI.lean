-- Prove2me | Theorems.hex_d0.hex_63.Thm_CompanionTheory_D_Upq_QuotSetU_expo_add_piI
-- name    : CompanionTheory.D.Upq.QuotSetU.expo_add_piI
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T02:42:14.856239+00:00
-- url     : https://prove2.me/theorems/d063524f-6338-5561-8323-d98aece8075a
-- title:
--   Quot Set U: expo add pi I
-- statement:
--   The Quot Set U construction uses the expo add pi I property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/BesselParameterIntegrals/SecondCountableQuotients/NContract.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/HarishChandraModules/BesselParameterIntegrals/SecondCountableQuotients/NContract.lean#L17-L21

import Mathlib
import Definitions.hex_76.hex_29.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SecondCountableQuotients_SGroup
import Definitions.hex_ee.hex_4b.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SecondCountableQuotients_NContract
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.QuotSetU
open PI PI.QuotSetU PI.QuotSetU.UnitaryGroupMassFormula PI.QuotSetU.UnitaryGroupMassFormula.SW
variable {k r : ℕ}
local notation "𝕄" => Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ

theorem CompanionTheory.D.Upq.QuotSetU.expo_add_piI (i : Fin (2 * r + k + 1)) : expo k r i + expo k r (piI k r i) = 0 := by sorry
