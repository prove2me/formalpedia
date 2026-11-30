-- Prove2me | Theorems.hex_82.hex_a3.Thm_LateralTheory_KummerTheory_ContCut_goal_of
-- name    : LateralTheory.KummerTheory.ContCut.goal_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:21:27.618711+00:00
-- url     : https://prove2.me/theorems/82a3f888-b2b2-4aa5-9cf3-be7e43c7297e
-- title:
--   Cont Cut: goal of
-- statement:
--   The Cont Cut construction uses the goal of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/ContCut.lean#L116-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/ContCut.lean#L116-L134

import Definitions.hex_ef.hex_35.Def_Development_EtaleCohomology_KummerTheory_InjSlice
import Definitions.hex_05.hex_4e.Def_Development_EtaleCohomology_KummerTheory_ContCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.ContCut

theorem LateralTheory.KummerTheory.ContCut.goal_of (h5 : Five) (hI : Ind) (hB : BC) (hM : MVnat) (hA : Aff) : Cont := by sorry
