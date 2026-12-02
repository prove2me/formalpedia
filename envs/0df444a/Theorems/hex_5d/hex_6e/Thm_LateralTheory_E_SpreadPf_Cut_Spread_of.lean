-- Prove2me | Theorems.hex_5d.hex_6e.Thm_LateralTheory_E_SpreadPf_Cut_Spread_of
-- name    : LateralTheory.E.SpreadPf.Cut.Spread_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T16:47:58.075171+00:00
-- url     : https://prove2.me/theorems/5d6ec289-b64f-51bf-9e4d-85023800bb23
-- title:
--   Cut: Spread of
-- statement:
--   The Cut construction uses the Spread of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EtaleSpreading/EtSpreadsOf.lean#L28-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EtaleSpreading/EtSpreadsOf.lean#L28-L29

import Definitions.hex_48.hex_70.Def_Development_EtaleCohomology_EtaleSheaves_EtaleSpreading_EtSpreads
import Definitions.hex_fc.hex_6d.Def_Development_EtaleCohomology_EtaleSheaves_EtaleSpreading_EtSpreadsOf
import Theorems.hex_1d.hex_5f.Thm_LateralTheory_E_SpreadPf_Spread_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits LateralTheory.E.t_E3Cut
open LateralTheory LateralTheory.E LateralTheory.E.SpreadPf LateralTheory.E.SpreadPf.Cut

theorem LateralTheory.E.SpreadPf.Cut.Spread_of (hF : FPSpreads) (hS : EtStage) : LateralTheory.E.DescendPf.Spread := by sorry
