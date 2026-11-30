-- Prove2me | Theorems.hex_c4.hex_2b.Thm_RootFieldNumerics_M5_Maj_sub
-- name    : RootFieldNumerics.M5.Maj.sub
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:16:47.371133+00:00
-- url     : https://prove2.me/theorems/c42bb385-c3bb-51b0-b7cc-a56c25d2ac14
-- title:
--   Maj: sub
-- statement:
--   The Maj construction uses the sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/RrCoeffSucc.lean#L44-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/RrCoeffSucc.lean#L44-L46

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

theorem RootFieldNumerics.M5.Maj.sub {f g : Polynomial ℝ} {c d A : ℝ} (hf : Maj f c A) (hg : Maj g d A) : Maj (f - g) (c + d) A := by sorry
