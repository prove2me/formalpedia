-- Prove2me | Theorems.hex_ca.hex_15.Thm_RootFieldNumerics_M5_Maj_mono
-- name    : RootFieldNumerics.M5.Maj.mono
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:07:55.187016+00:00
-- url     : https://prove2.me/theorems/ca15523f-a466-5916-99fb-1467cd70bcc5
-- title:
--   Maj: mono
-- statement:
--   The Maj construction uses the mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/RrCoeffSucc.lean#L14-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/RrCoeffSucc.lean#L14-L21

import Definitions.hex_66.hex_2b.Def_Development_WeilBound_CoreStatements_FlagImmersions_AltCMul
import Definitions.hex_f6.hex_38.Def_Development_WeilBound_CoreStatements_FlagImmersions_RrCoeffSucc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open RootFieldNumerics RootFieldNumerics.M5

theorem RootFieldNumerics.M5.Maj.mono {f : Polynomial ℝ} {c A c' A' : ℝ} (h : Maj f c A) (hA : 0 ≤ A) (hc : c ≤ c') (hA' : A ≤ A') :
    Maj f c' A' := by sorry
