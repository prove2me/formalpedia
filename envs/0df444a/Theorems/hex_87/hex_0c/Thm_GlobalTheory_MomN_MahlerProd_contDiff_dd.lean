-- Prove2me | Theorems.hex_87.hex_0c.Thm_GlobalTheory_MomN_MahlerProd_contDiff_dd
-- name    : GlobalTheory.MomN.MahlerProd.contDiff_dd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:46:29.101998+00:00
-- url     : https://prove2.me/theorems/870c3924-d3e8-47c2-a2c6-02bbd63720d7
-- title:
--   Mahler Prod: cont Diff dd
-- statement:
--   The Mahler Prod construction uses the cont Diff dd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MahlerJetCoefficientMul.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MahlerJetCoefficientMul.lean#L17-L18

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

theorem GlobalTheory.MomN.MahlerProd.contDiff_dd (u : V) {f : V → ℂ} (hf : ContDiff ℂ ∞ f) : ContDiff ℂ ∞ (dd u f) := by sorry
