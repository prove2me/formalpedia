-- Prove2me | Theorems.hex_6f.hex_24.Thm_GlobalTheory_MomN_MahlerProd_ddl_append
-- name    : GlobalTheory.MomN.MahlerProd.ddl_append
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:00:13.276708+00:00
-- url     : https://prove2.me/theorems/6f244ec5-09ab-5697-a01f-1e8789e2fdab
-- title:
--   Mahler Prod: ddl append
-- statement:
--   The Mahler Prod construction uses the ddl append property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MahlerJetCoefficientMul.lean#L57-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MahlerJetCoefficientMul.lean#L57-L59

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

theorem GlobalTheory.MomN.MahlerProd.ddl_append {κ : Type} (v : κ → V) (f : V → ℂ) (L L' : List κ) :
    ddl v (L ++ L') f = ddl v L (ddl v L' f) := by sorry
