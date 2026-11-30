-- Prove2me | Theorems.hex_9a.hex_c3.Thm_LateralTheory_E_LeafPairRelPf_LeafPairRel_of
-- name    : LateralTheory.E.LeafPairRelPf.LeafPairRel_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:04:29.226941+00:00
-- url     : https://prove2.me/theorems/9ac3506d-d81f-5096-a0d7-a39049272ead
-- title:
--   Leaf Pair Rel Pf: Leaf Pair Rel of
-- statement:
--   The Leaf Pair Rel Pf construction uses the Leaf Pair Rel of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafPairRelPf.lean#L21-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafPairRelPf.lean#L21-L43

import Definitions.hex_6a.hex_49.Def_Development_EtaleCohomology_EtaleSheaves_LeafTripleFPPf
import Definitions.hex_f2.hex_a1.Def_Development_EtaleCohomology_EtaleSheaves_LeafPairRelPf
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
  LateralTheory.E.LeafDescendFPPf LateralTheory.E.LeafTripleFPPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafPairRelPf

theorem LateralTheory.E.LeafPairRelPf.LeafPairRel_of (hO : LeafObjFP) (hF : LeafFactorStage) : LeafPairRel := by sorry
