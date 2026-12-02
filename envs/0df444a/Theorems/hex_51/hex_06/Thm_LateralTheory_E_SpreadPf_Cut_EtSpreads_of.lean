-- Prove2me | Theorems.hex_51.hex_06.Thm_LateralTheory_E_SpreadPf_Cut_EtSpreads_of
-- name    : LateralTheory.E.SpreadPf.Cut.EtSpreads_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T16:47:57.221402+00:00
-- url     : https://prove2.me/theorems/5106d8f7-416c-5747-9899-2684ec1eb88d
-- title:
--   Cut: Et Spreads of
-- statement:
--   The Cut construction uses the Et Spreads of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EtaleSpreading/EtSpreadsOf.lean#L18-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/EtaleSpreading/EtSpreadsOf.lean#L18-L26

import Definitions.hex_48.hex_70.Def_Development_EtaleCohomology_EtaleSheaves_EtaleSpreading_EtSpreads
import Definitions.hex_fc.hex_6d.Def_Development_EtaleCohomology_EtaleSheaves_EtaleSpreading_EtSpreadsOf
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

theorem LateralTheory.E.SpreadPf.Cut.EtSpreads_of (hF : FPSpreads) (hS : EtStage) : LateralTheory.E.SpreadPf.EtSpreads := by sorry
