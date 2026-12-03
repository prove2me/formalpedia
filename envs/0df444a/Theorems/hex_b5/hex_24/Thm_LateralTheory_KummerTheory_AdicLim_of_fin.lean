-- Prove2me | Theorems.hex_b5.hex_24.Thm_LateralTheory_KummerTheory_AdicLim_of_fin
-- name    : LateralTheory.KummerTheory.AdicLim_of_fin
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T01:26:19.414095+00:00
-- url     : https://prove2.me/theorems/b5245397-f1f1-5976-a4cd-627038465859
-- title:
--   Kummer Theory: Adic Lim of fin
-- statement:
--   The Kummer Theory construction uses the Adic Lim of fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/AdicLimPfGlue.lean#L5-L5
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/AdicLimPfGlue.lean#L5-L5

import Definitions.hex_61.hex_83.Def_Development_EtaleCohomology_KummerTheory_AdicLimPfCok
import Definitions.hex_c2.hex_1a.Def_Development_EtaleCohomology_KummerTheory_AdicLimPfGlue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.KummerTheory

theorem LateralTheory.KummerTheory.AdicLim_of_fin (hF : AdicFin) : AdicLim := by sorry
