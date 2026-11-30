-- Prove2me | Theorems.hex_84.hex_09.Thm_LateralTheory_E_LeafInclDescendPf_LeafInclDescend_of
-- name    : LateralTheory.E.LeafInclDescendPf.LeafInclDescend_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:12:48.833729+00:00
-- url     : https://prove2.me/theorems/8409a793-c73b-4020-87c1-4b22bff2046f
-- title:
--   Leaf Incl Descend Pf: Leaf Incl Descend of
-- statement:
--   The Leaf Incl Descend Pf construction uses the Leaf Incl Descend of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafInclDescendPf.lean#L32-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafInclDescendPf.lean#L32-L42

import Definitions.hex_74.hex_a4.Def_Development_EtaleCohomology_EtaleSheaves_LeafObjGluePf
import Definitions.hex_1a.hex_ea.Def_Development_EtaleCohomology_EtaleSheaves_LeafInclDescendPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut LateralTheory.E.LeafDescendFPPf
  LateralTheory.E.LeafObjFPPf LateralTheory.E.LeafObjGluePf
open LateralTheory LateralTheory.E LateralTheory.E.LeafInclDescendPf

theorem LateralTheory.E.LeafInclDescendPf.LeafInclDescend_of (hP : LeafInclPiece) : LeafInclDescend := by sorry
