-- Prove2me | Theorems.hex_61.hex_eb.Thm_LateralTheory_E_LeafObjAffPf_LeafObjAff_of
-- name    : LateralTheory.E.LeafObjAffPf.LeafObjAff_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:05:48.757282+00:00
-- url     : https://prove2.me/theorems/61ebd47a-a5a4-4e79-a0d6-4a0ed7d180a5
-- title:
--   Leaf Obj Aff Pf: Leaf Obj Aff of
-- statement:
--   The Leaf Obj Aff Pf construction uses the Leaf Obj Aff of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafObjAffPf.lean#L42-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafObjAffPf.lean#L42-L57

import Definitions.hex_3f.hex_b2.Def_Development_EtaleCohomology_EtaleSheaves_LeafObjFPPf
import Definitions.hex_a2.hex_4f.Def_Development_EtaleCohomology_EtaleSheaves_LeafObjAffPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct
open LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut LateralTheory.E.LeafDescendFPPf LateralTheory.E.LeafObjFPPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafObjAffPf

theorem LateralTheory.E.LeafObjAffPf.LeafObjAff_of : LeafObjAff := by sorry
