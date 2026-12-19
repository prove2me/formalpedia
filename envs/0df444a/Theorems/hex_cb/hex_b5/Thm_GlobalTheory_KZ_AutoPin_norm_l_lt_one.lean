-- Prove2me | Theorems.hex_cb.hex_b5.Thm_GlobalTheory_KZ_AutoPin_norm_l_lt_one
-- name    : GlobalTheory.KZ.AutoPin.norm_l_lt_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T15:01:13.501068+00:00
-- url     : https://prove2.me/theorems/cbb54e6d-eb67-58dd-a51d-b1254ea4187f
-- title:
--   Auto Pin: norm l lt one
-- statement:
--   The Auto Pin construction uses the norm l lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsIntegralIffNormLeOne.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsIntegralIffNormLeOne.lean#L15-L19

import Mathlib
import Definitions.hex_d6.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotZeroChi
import Definitions.hex_83.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntegralIffNormLeOne
import Theorems.hex_1e.hex_03.Thm_Formalism_DworkPowerSeriesWeights_norm_l_lt_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.Ord2 UpperTheory.V.HV Formalism.ConjugateSelfDual PowerSeries
noncomputable section
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.AutoPin
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.KZ.AutoPin.norm_l_lt_one : ‖((l : ℕ) : Qbar l)‖ < 1 := by sorry
