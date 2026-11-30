-- Prove2me | Theorems.hex_8a.hex_89.Thm_LateralTheory_E_LeafDescendVCut_goal_of
-- name    : LateralTheory.E.LeafDescendVCut.goal_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:04:20.56589+00:00
-- url     : https://prove2.me/theorems/8a890de5-2a9c-5026-b084-ab2c1f1ff904
-- title:
--   Leaf Descend VCut: goal of
-- statement:
--   The Leaf Descend VCut construction uses the goal of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafDescendVCut.lean#L52-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafDescendVCut.lean#L52-L62

import Definitions.hex_15.hex_e3.Def_Development_EtaleCohomology_EtaleSheaves_LeafSpreadVCut
import Definitions.hex_23.hex_93.Def_Development_EtaleCohomology_EtaleSheaves_LeafDescendVCut
import Theorems.hex_e0.hex_fd.Thm_LateralTheory_E_E4_goal_of
import Theorems.hex_17.hex_05.Thm_LateralTheory_E_LeafGeoCut_goal_of
import Theorems.hex_7f.hex_a7.Thm_LateralTheory_E_LeafGeoVCut_goal_of
import Theorems.hex_33.hex_2e.Thm_LateralTheory_E_LeafSpreadVCut_goal_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4
open LateralTheory LateralTheory.E LateralTheory.E.LeafDescendVCut

theorem LateralTheory.E.LeafDescendVCut.goal_of (hA : LeafDescendChain) (hB : LeafDescendMap) (hC : LeafBaseChange) (hI : LeafIrred)
    (hD : LeafDimBound) : LateralTheory.E.LeafSpreadVCut.LeafDescendV := by sorry
