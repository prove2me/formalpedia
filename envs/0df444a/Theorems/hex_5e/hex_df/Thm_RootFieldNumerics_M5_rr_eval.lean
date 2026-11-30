-- Prove2me | Theorems.hex_5e.hex_df.Thm_RootFieldNumerics_M5_rr_eval
-- name    : RootFieldNumerics.M5.rr_eval
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T11:16:46.533134+00:00
-- url     : https://prove2.me/theorems/5edf27a8-95d7-59b8-a09b-d3c36a23b153
-- title:
--   M5: rr eval
-- statement:
--   The M5 construction uses the rr eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/RrCoeffSucc.lean#L112-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/FlagImmersions/RrCoeffSucc.lean#L112-L121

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
variable {R : Type} [CommRing R]

theorem RootFieldNumerics.M5.rr_eval (w : ℕ → R) : ∀ m N a : ℕ, a < N → (rr w m N).eval (w a) = w a ^ m
  := by sorry
