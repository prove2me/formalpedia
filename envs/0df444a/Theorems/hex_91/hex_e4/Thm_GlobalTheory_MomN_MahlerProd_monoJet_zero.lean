-- Prove2me | Theorems.hex_91.hex_e4.Thm_GlobalTheory_MomN_MahlerProd_monoJet_zero
-- name    : GlobalTheory.MomN.MahlerProd.monoJet_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:00:21.111843+00:00
-- url     : https://prove2.me/theorems/91e45dfd-0f20-44d9-8594-6980cb9348b5
-- title:
--   Mahler Prod: mono Jet zero
-- statement:
--   The Mahler Prod construction uses the mono Jet zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MahlerJetCoefficientMul.lean#L102-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MahlerJetCoefficientMul.lean#L102-L104

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_a4.hex_64.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MahlerJetCoefficientMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MomN GlobalTheory.MomN.MahlerProd
open GlobalTheory.MomN
open scoped ContDiff
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem GlobalTheory.MomN.MahlerProd.monoJet_zero {κ : Type} [Fintype κ] (v : κ → V) {f : V → ℂ} (hf : ContDiff ℂ ∞ f) :
    monoJet v f 0 = f 0 := by sorry
