-- Prove2me | Theorems.hex_87.hex_d2.Thm_LateralTheory_E_LeafSpreadSmoothPf_LeafSpreadSmoothAffAt_of
-- name    : LateralTheory.E.LeafSpreadSmoothPf.LeafSpreadSmoothAffAt_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:06:47.63843+00:00
-- url     : https://prove2.me/theorems/87d21403-f32a-55b0-8166-4a7ca2ef37e4
-- title:
--   Leaf Spread Smooth Pf: Leaf Spread Smooth Aff At of
-- statement:
--   The Leaf Spread Smooth Pf construction uses the Leaf Spread Smooth Aff At of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSpreadSmoothPf.lean#L92-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSpreadSmoothPf.lean#L92-L102

import Definitions.hex_6b.hex_c1.Def_Development_EtaleCohomology_EtaleSheaves_PropertyDescent_LeafPropsDescendOf
import Definitions.hex_f2.hex_26.Def_Development_EtaleCohomology_EtaleSheaves_LeafSpreadSmoothPf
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
  LateralTheory.E.LeafPropsDescendPf LateralTheory.E.LeafPropsDescendPf.Split
open LateralTheory LateralTheory.E LateralTheory.E.LeafSpreadSmoothPf

theorem LateralTheory.E.LeafSpreadSmoothPf.LeafSpreadSmoothAffAt_of (hA : LeafSpreadSmoothAffSm) (hB : LeafSpreadRelDim) : LeafSpreadSmoothAffAt := by sorry
