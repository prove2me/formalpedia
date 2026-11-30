-- Prove2me | Theorems.hex_b6.hex_db.Thm_LateralTheory_E_LeafInclPiecePf_LeafInclPiece_of
-- name    : LateralTheory.E.LeafInclPiecePf.LeafInclPiece_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:12:23.502539+00:00
-- url     : https://prove2.me/theorems/b6dbfaed-4be5-5a42-baf9-910d28e3af21
-- title:
--   Leaf Incl Piece Pf: Leaf Incl Piece of
-- statement:
--   The Leaf Incl Piece Pf construction uses the Leaf Incl Piece of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafInclPiecePf.lean#L58-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafInclPiecePf.lean#L58-L73

import Definitions.hex_1a.hex_ea.Def_Development_EtaleCohomology_EtaleSheaves_LeafInclDescendPf
import Definitions.hex_5d.hex_74.Def_Development_EtaleCohomology_EtaleSheaves_LeafInclPiecePf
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
  LateralTheory.E.LeafObjFPPf LateralTheory.E.LeafObjGluePf LateralTheory.E.LeafInclDescendPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafInclPiecePf

theorem LateralTheory.E.LeafInclPiecePf.LeafInclPiece_of (hA : LeafInclMap) (hB : LeafInclOpen) : LeafInclPiece := by sorry
