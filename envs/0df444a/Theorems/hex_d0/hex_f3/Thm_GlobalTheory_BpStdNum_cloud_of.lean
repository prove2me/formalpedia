-- Prove2me | Theorems.hex_d0.hex_f3.Thm_GlobalTheory_BpStdNum_cloud_of
-- name    : GlobalTheory.BpStdNum.cloud_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T21:33:55.048124+00:00
-- url     : https://prove2.me/theorems/d0f3138c-f394-5f20-8676-f3906aa41d05
-- title:
--   Bp Std Num: cloud of
-- statement:
--   The Bp Std Num construction uses the cloud of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/NumOfStdHyp.lean#L80-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/NumOfStdHyp.lean#L80-L84

import Mathlib
import Definitions.hex_03.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Jets_SupWOfSup
import Definitions.hex_83.hex_ba.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LeadMinorK
import Definitions.hex_e7.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_NumOfStdHyp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open BpJoin Formalism.FourierDecayAlt Formalism.MainNotions.S.ThB
open GlobalTheory GlobalTheory.BpStdNum
variable {k r : ℕ} {lam : Fin (2 * r + k + 1) → ℝ} {u : ℕ → ℝ}

theorem GlobalTheory.BpStdNum.cloud_of
    (hI : Formalism.MainNotions.S.InterlaceS (k := k) (by omega) (fun i => u (i.val + 1)) lam)
    (a : Fin (2 * r + k + 1)) (ha : a.val + 1 < k) :
    IsCloud (fun i : Fin k => u (i.val + 1)) lam a := by sorry
