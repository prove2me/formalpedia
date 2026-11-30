-- Prove2me | Theorems.hex_a9.hex_6b.Thm_LateralTheory_E_LeafPicCut_goal_of
-- name    : LateralTheory.E.LeafPicCut.goal_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:38:22.133286+00:00
-- url     : https://prove2.me/theorems/a96b1fb9-d984-4a61-b9f1-7e4aec952448
-- title:
--   Leaf Pic Cut: goal of
-- statement:
--   The Leaf Pic Cut construction uses the goal of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafPicCut.lean#L31-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafPicCut.lean#L31-L56

import Definitions.hex_95.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_H0TwistOverClosedField
import Definitions.hex_b0.hex_6a.Def_Development_EtaleCohomology_EtaleSheaves_LeafPicCut
import Theorems.hex_e0.hex_fd.Thm_LateralTheory_E_E4_goal_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open nonZeroDivisors
open LateralTheory LateralTheory.E LateralTheory.E.LeafPicCut

theorem LateralTheory.E.LeafPicCut.goal_of (hT : LeafTorsPrime) (hS : LeafSelPic) (hB : LeafBound) (hR : LeafRigid) : LateralTheory.E.E4.LeafPic := by sorry
