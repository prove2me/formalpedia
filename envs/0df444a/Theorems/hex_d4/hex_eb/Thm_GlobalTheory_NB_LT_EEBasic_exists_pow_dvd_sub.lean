-- Prove2me | Theorems.hex_d4.hex_eb.Thm_GlobalTheory_NB_LT_EEBasic_exists_pow_dvd_sub
-- name    : GlobalTheory.NB.LT.EEBasic.exists_pow_dvd_sub
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:23:25.606377+00:00
-- url     : https://prove2.me/theorems/d4eb1af0-a32b-46cb-a0c0-1c5891557fd7
-- title:
--   EEBasic: exists pow dvd sub
-- statement:
--   The EEBasic construction uses the exists pow dvd sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CDvdOfDvdXPowMul.lean#L34-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CDvdOfDvdXPowMul.lean#L34-L39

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
variable {B : Type} [CommRing B] (b : B)

theorem GlobalTheory.NB.LT.EEBasic.exists_pow_dvd_sub (k : ℕ) (x : AdicCompletion (Ideal.span {b}) B) :
    ∃ c : B, (algebraMap B (AdicCompletion (Ideal.span {b}) B) b) ^ k ∣
      x - algebraMap B (AdicCompletion (Ideal.span {b}) B) c := by sorry
