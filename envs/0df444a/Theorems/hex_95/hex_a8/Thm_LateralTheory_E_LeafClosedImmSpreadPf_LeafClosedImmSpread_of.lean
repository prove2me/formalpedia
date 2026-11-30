-- Prove2me | Theorems.hex_95.hex_a8.Thm_LateralTheory_E_LeafClosedImmSpreadPf_LeafClosedImmSpread_of
-- name    : LateralTheory.E.LeafClosedImmSpreadPf.LeafClosedImmSpread_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:11:36.955411+00:00
-- url     : https://prove2.me/theorems/95a8a516-2cc9-5add-a99b-9c6400ac3cd5
-- title:
--   Leaf Closed Imm Spread Pf: Leaf Closed Imm Spread of
-- statement:
--   The Leaf Closed Imm Spread Pf construction uses the Leaf Closed Imm Spread of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafClosedImmSpreadPf.lean#L24-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafClosedImmSpreadPf.lean#L24-L48

import Definitions.hex_3c.hex_b7.Def_Development_EtaleCohomology_EtaleSheaves_LeafSpreadSeparatedPf
import Definitions.hex_a2.hex_28.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsClosedImmersionDescendsToSubring
import Definitions.hex_45.hex_95.Def_Development_EtaleCohomology_EtaleSheaves_LeafClosedImmSpreadPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut LateralTheory.E.LeafSpreadSeparatedPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafClosedImmSpreadPf

theorem LateralTheory.E.LeafClosedImmSpreadPf.LeafClosedImmSpread_of : LeafClosedImmSpread := by sorry
