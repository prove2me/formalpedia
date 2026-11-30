-- Prove2me | Theorems.hex_cb.hex_22.Thm_LateralTheory_E_LeafSSCut_goal_of
-- name    : LateralTheory.E.LeafSSCut.goal_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:38:26.528355+00:00
-- url     : https://prove2.me/theorems/cb223ef4-70a6-54d1-9175-d81778129658
-- title:
--   Leaf SSCut: goal of
-- statement:
--   The Leaf SSCut construction uses the goal of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSSCut.lean#L31-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSSCut.lean#L31-L36

import Definitions.hex_95.hex_03.Def_Development_EtaleCohomology_EtaleSheaves_H0TwistOverClosedField
import Definitions.hex_c4.hex_59.Def_Development_EtaleCohomology_EtaleSheaves_LeafSSCut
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafSSCut

theorem LateralTheory.E.LeafSSCut.goal_of (h1 : LeafFilt) (h2 : LeafCompare) (h3 : LeafTerms) : E4.LeafSS := by sorry
