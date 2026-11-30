-- Prove2me | Theorems.hex_82.hex_27.Thm_LateralTheory_E_LeafStalkSmoothClosedPf_LeafStalkSmoothClosed_of
-- name    : LateralTheory.E.LeafStalkSmoothClosedPf.LeafStalkSmoothClosed_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:59:59.491475+00:00
-- url     : https://prove2.me/theorems/822728e5-63ba-4baf-a934-955f36375970
-- title:
--   Leaf Stalk Smooth Closed Pf: Leaf Stalk Smooth Closed of
-- statement:
--   The Leaf Stalk Smooth Closed Pf construction uses the Leaf Stalk Smooth Closed of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafStalkSmoothClosedPf.lean#L41-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafStalkSmoothClosedPf.lean#L41-L57

import Definitions.hex_5e.hex_be.Def_Development_EtaleCohomology_EtaleSheaves_LeafSmoothOfNormalPf
import Definitions.hex_07.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SpanFinrankMaximalIdealLeNcardOfLeSupSq
import Definitions.hex_83.hex_34.Def_Development_EtaleCohomology_EtaleSheaves_LeafStalkSmoothClosedPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 Order
open LateralTheory LateralTheory.E LateralTheory.E.LeafStalkSmoothClosedPf
set_option backward.isDefEq.respectTransparency false

theorem LateralTheory.E.LeafStalkSmoothClosedPf.LeafStalkSmoothClosed_of : LateralTheory.E.LeafSmoothOfNormalPf.LeafStalkSmoothClosed := by sorry
