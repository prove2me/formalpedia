-- Prove2me | Theorems.hex_a1.hex_83.Thm_GlobalTheory_KZ_AutoPin_isIntegral_iff_norm_le_one
-- name    : GlobalTheory.KZ.AutoPin.isIntegral_iff_norm_le_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T15:01:27.441303+00:00
-- url     : https://prove2.me/theorems/a18350f3-13bf-50be-b288-5bcfc574ef18
-- title:
--   Auto Pin: is Integral iff norm le one
-- statement:
--   The Auto Pin construction uses the is Integral iff norm le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsIntegralIffNormLeOne.lean#L61-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsIntegralIffNormLeOne.lean#L61-L73

import Mathlib
import Definitions.hex_d6.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotZeroChi
import Definitions.hex_83.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIntegralIffNormLeOne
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

theorem GlobalTheory.KZ.AutoPin.isIntegral_iff_norm_le_one (x : Qbar l) : IsIntegral ℤ_[l] x ↔ ‖x‖ ≤ 1 := by sorry
