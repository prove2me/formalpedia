-- Prove2me | Theorems.hex_a1.hex_20.Thm_LateralTheory_E_SpreadPf_Main_Spread_of
-- name    : LateralTheory.E.SpreadPf.Main.Spread_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T17:28:48.384321+00:00
-- url     : https://prove2.me/theorems/a1208f86-4719-505d-af89-2590e3ede1bc
-- title:
--   Main: Spread of
-- statement:
--   The Main construction uses the Spread of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EtaleSpreading/SpreadOf.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EtaleSpreading/SpreadOf.lean#L5-L6

import Definitions.hex_90.hex_dc.Def_Development_EtaleCohomology_EtaleSheaves_EtaleSpreading_FPProof
import Definitions.hex_27.hex_51.Def_Development_EtaleCohomology_EtaleSheaves_EtaleSpreading_SpreadOf
import Theorems.hex_5d.hex_6e.Thm_LateralTheory_E_SpreadPf_Cut_Spread_of
import Theorems.hex_1d.hex_5f.Thm_LateralTheory_E_SpreadPf_Spread_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.E LateralTheory.E.SpreadPf LateralTheory.E.SpreadPf.Main

theorem LateralTheory.E.SpreadPf.Main.Spread_of (hS : LateralTheory.E.SpreadPf.Cut.EtStage) : LateralTheory.E.DescendPf.Spread := by sorry
