-- Prove2me | Theorems.hex_97.hex_7f.Thm_LateralTheory_E_LeafSpreadSmoothPf_LeafSpreadSmooth_of_aff
-- name    : LateralTheory.E.LeafSpreadSmoothPf.LeafSpreadSmooth_of_aff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:07:04.214599+00:00
-- url     : https://prove2.me/theorems/977f5ffa-4364-5498-8d77-af5cb02e35ae
-- title:
--   Leaf Spread Smooth Pf: Leaf Spread Smooth of aff
-- statement:
--   The Leaf Spread Smooth Pf construction uses the Leaf Spread Smooth of aff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSpreadSmoothPf.lean#L44-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSpreadSmoothPf.lean#L44-L77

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

theorem LateralTheory.E.LeafSpreadSmoothPf.LeafSpreadSmooth_of_aff (hA : LeafSpreadSmoothAff) : LeafSpreadSmooth := by sorry
