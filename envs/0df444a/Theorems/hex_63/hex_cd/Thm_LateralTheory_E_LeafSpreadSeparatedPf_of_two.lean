-- Prove2me | Theorems.hex_63.hex_cd.Thm_LateralTheory_E_LeafSpreadSeparatedPf_of_two
-- name    : LateralTheory.E.LeafSpreadSeparatedPf.of_two
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:09:37.064128+00:00
-- url     : https://prove2.me/theorems/63cd40ee-26ff-5d31-93be-d7a5399d3517
-- title:
--   Leaf Spread Separated Pf: of two
-- statement:
--   The Leaf Spread Separated Pf construction uses the of two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSpreadSeparatedPf.lean#L57-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSpreadSeparatedPf.lean#L57-L68

import Definitions.hex_c8.hex_ed.Def_Development_EtaleCohomology_EtaleSheaves_LeafSpreadProperPf
import Definitions.hex_3c.hex_b7.Def_Development_EtaleCohomology_EtaleSheaves_LeafSpreadSeparatedPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut LateralTheory.E.LeafDescendChainPf
  LateralTheory.E.LeafPropsDescendPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafSpreadSeparatedPf

theorem LateralTheory.E.LeafSpreadSeparatedPf.of_two (hC : LeafClosedImmSpread) (hD : LeafDiagBC) :
    LateralTheory.E.LeafSpreadProperPf.LeafSpreadSeparated := by sorry
