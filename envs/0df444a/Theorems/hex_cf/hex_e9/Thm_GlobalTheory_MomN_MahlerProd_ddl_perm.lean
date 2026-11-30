-- Prove2me | Theorems.hex_cf.hex_e9.Thm_GlobalTheory_MomN_MahlerProd_ddl_perm
-- name    : GlobalTheory.MomN.MahlerProd.ddl_perm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:01:13.744944+00:00
-- url     : https://prove2.me/theorems/cfe976ba-52bc-4caa-adf1-2abe896a867a
-- title:
--   Mahler Prod: ddl perm
-- statement:
--   The Mahler Prod construction uses the ddl perm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MahlerJetCoefficientMul.lean#L49-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MahlerJetCoefficientMul.lean#L49-L55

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

theorem GlobalTheory.MomN.MahlerProd.ddl_perm {κ : Type} (v : κ → V) {f : V → ℂ} (hf : ContDiff ℂ ∞ f) {L L' : List κ} (h : L.Perm L') :
    ddl v L f = ddl v L' f := by sorry
