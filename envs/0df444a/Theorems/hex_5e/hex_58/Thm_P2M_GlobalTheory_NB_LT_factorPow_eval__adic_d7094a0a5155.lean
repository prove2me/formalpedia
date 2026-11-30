-- Prove2me | Theorems.hex_5e.hex_58.Thm_P2M_GlobalTheory_NB_LT_factorPow_eval__adic_d7094a0a5155
-- name    : P2M_GlobalTheory_NB_LT_factorPow_eval__adic_d7094a0a5155
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:28:59.11324+00:00
-- url     : https://prove2.me/theorems/5e5814df-7afe-4f4b-96e6-7668803e1d89
-- title:
--   P2 M Global Theory NB LT factor Pow eval  adic d7094a0a5155: P2 M Global Theory NB LT factor Pow eval  adic d7094a0a5155
-- statement:
--   The P2 M Global Theory NB LT factor Pow eval  adic d7094a0a5155 construction uses the P2 M Global Theory NB LT factor Pow eval  adic d7094a0a5155 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsAdicCompletionExtension.lean#L8-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsAdicCompletionExtension.lean#L8-L16

import Mathlib
import Definitions.hex_4f.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DvdSubOfDvdSubX
import Definitions.hex_6d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAdicCompletionExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.NB.LT
open GlobalTheory GlobalTheory.NB GlobalTheory.NB.LT

theorem P2M_GlobalTheory_NB_LT_factorPow_eval__adic_d7094a0a5155 {B : Type} [CommRing B] (J : Ideal B) {m n : ℕ} (h : m ≤ n)
    (x : AdicCompletion J B) :
    Ideal.Quotient.factorPow J h (AdicCompletion.evalₐ J n x) = AdicCompletion.evalₐ J m x := by sorry

alias «GlobalTheory».«NB».«LT».«factorPow_evalₐ_adic» := P2M_GlobalTheory_NB_LT_factorPow_eval__adic_d7094a0a5155
