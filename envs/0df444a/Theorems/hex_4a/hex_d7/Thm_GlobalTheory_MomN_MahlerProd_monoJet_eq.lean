-- Prove2me | Theorems.hex_4a.hex_d7.Thm_GlobalTheory_MomN_MahlerProd_monoJet_eq
-- name    : GlobalTheory.MomN.MahlerProd.monoJet_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:46:31.063232+00:00
-- url     : https://prove2.me/theorems/4ad7c2da-c1ec-41d6-a0e5-ecb0901b9b58
-- title:
--   Mahler Prod: mono Jet eq
-- statement:
--   The Mahler Prod construction uses the mono Jet eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MahlerJetCoefficientMul.lean#L61-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MahlerJetCoefficientMul.lean#L61-L63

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

theorem GlobalTheory.MomN.MahlerProd.monoJet_eq {κ : Type} [Fintype κ] (v : κ → V) {f : V → ℂ} (hf : ContDiff ℂ ∞ f) (m : κ →₀ ℕ) :
    monoJet v f m = ddl v m.toMultiset.toList f 0 := by sorry
