-- Prove2me | Theorems.hex_a9.hex_c0.Thm_GlobalTheory_NB_LT_EEBasic_C_dvd_of_dvd_X_pow_mul
-- name    : GlobalTheory.NB.LT.EEBasic.C_dvd_of_dvd_X_pow_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:23:00.213544+00:00
-- url     : https://prove2.me/theorems/a9c0f198-432a-52ae-89a7-5a0ce63749be
-- title:
--   EEBasic: C dvd of dvd X pow mul
-- statement:
--   The EEBasic construction uses the C dvd of dvd X pow mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CDvdOfDvdXPowMul.lean#L63-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CDvdOfDvdXPowMul.lean#L63-L67

import Mathlib
import Definitions.hex_4f.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvdSubOfDvdSubX
import Definitions.hex_c2.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CDvdOfDvdXPowMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries GlobalTheory.NB.LT
open GlobalTheory GlobalTheory.NB GlobalTheory.NB.LT GlobalTheory.NB.LT.EEBasic
variable {O : Type} [CommRing O]

theorem GlobalTheory.NB.LT.EEBasic.C_dvd_of_dvd_X_pow_mul (c : O) (m : ℕ) (a : O⟦X⟧) (h : C c ∣ X ^ m * a) : C c ∣ a := by sorry
