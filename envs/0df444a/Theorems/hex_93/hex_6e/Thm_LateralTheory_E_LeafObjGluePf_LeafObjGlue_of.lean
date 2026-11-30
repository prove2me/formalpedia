-- Prove2me | Theorems.hex_93.hex_6e.Thm_LateralTheory_E_LeafObjGluePf_LeafObjGlue_of
-- name    : LateralTheory.E.LeafObjGluePf.LeafObjGlue_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:05:55.454674+00:00
-- url     : https://prove2.me/theorems/936ea1de-9f58-50fa-88f6-ff421d833c46
-- title:
--   Leaf Obj Glue Pf: Leaf Obj Glue of
-- statement:
--   The Leaf Obj Glue Pf construction uses the Leaf Obj Glue of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafObjGluePf.lean#L49-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafObjGluePf.lean#L49-L54

import Definitions.hex_3f.hex_b2.Def_Development_EtaleCohomology_EtaleSheaves_LeafObjFPPf
import Definitions.hex_74.hex_a4.Def_Development_EtaleCohomology_EtaleSheaves_LeafObjGluePf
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
  LateralTheory.E.LeafObjFPPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafObjGluePf
variable {k : Type} [Field k] {Ω : Type} [Field Ω] [Algebra k Ω]

theorem LateralTheory.E.LeafObjGluePf.LeafObjGlue_of (hI : LeafInclDescend) (hG : LeafGlueTwo) : LeafObjGlue := by sorry
