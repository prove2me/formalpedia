-- Prove2me | Theorems.hex_c2.hex_b4.Thm_GlobalTheory_MomN_MahlerProd_ddl_add
-- name    : GlobalTheory.MomN.MahlerProd.ddl_add
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:00:27.210129+00:00
-- url     : https://prove2.me/theorems/c2b4943c-28b3-5afa-ab44-7858af9fe815
-- title:
--   Mahler Prod: ddl add
-- statement:
--   The Mahler Prod construction uses the ddl add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MahlerJetCoefficientMul.lean#L89-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MahlerJetCoefficientMul.lean#L89-L95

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

theorem GlobalTheory.MomN.MahlerProd.ddl_add {κ : Type} (v : κ → V) {F G : V → ℂ} (hF : ContDiff ℂ ∞ F) (hG : ContDiff ℂ ∞ G) :
    ∀ L : List κ, ddl v L (fun z => F z + G z) = fun z => ddl v L F z + ddl v L G z
  := by sorry
