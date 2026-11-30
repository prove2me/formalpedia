-- Prove2me | Theorems.hex_6d.hex_59.Thm_LateralTheory_E_LeafKillCut_goal_of
-- name    : LateralTheory.E.LeafKillCut.goal_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:38:29.769432+00:00
-- url     : https://prove2.me/theorems/6d59a24d-0e6d-5280-931e-bbfe0ba8a801
-- title:
--   Leaf Kill Cut: goal of
-- statement:
--   The Leaf Kill Cut construction uses the goal of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafKillCut.lean#L14-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafKillCut.lean#L14-L35

import Definitions.hex_95.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_H0TwistOverClosedField
import Definitions.hex_59.hex_33.Def_Development_EtaleCohomology_EtaleSheaves_LeafKillCut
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
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.LeafKillCut
open LateralTheory.E.E4

theorem LateralTheory.E.LeafKillCut.goal_of (hOne : LeafOne) : LateralTheory.E.E4.LeafKill := by sorry
