-- Prove2me | Theorems.hex_d4.hex_c9.Thm_LateralTheory_E_LeafSpreadSmoothAffSmPf_leafGenericSmooth_of
-- name    : LateralTheory.E.LeafSpreadSmoothAffSmPf.leafGenericSmooth_of
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:10:29.955937+00:00
-- url     : https://prove2.me/theorems/d4c90b43-eedd-4725-935b-9768da198f85
-- title:
--   Leaf Spread Smooth Aff Sm Pf: leaf Generic Smooth of
-- statement:
--   The Leaf Spread Smooth Aff Sm Pf construction uses the leaf Generic Smooth of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSpreadSmoothAffSmPf.lean#L146-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSpreadSmoothAffSmPf.lean#L146-L150

import Definitions.hex_f2.hex_26.Def_Development_EtaleCohomology_EtaleSheaves_LeafSpreadSmoothPf
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Definitions.hex_18.hex_70.Def_Development_EtaleCohomology_EtaleSheaves_LeafSpreadSmoothAffSmPf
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
  LateralTheory.E.LeafPropsDescendPf LateralTheory.E.LeafPropsDescendPf.Split LateralTheory.E.LeafSpreadSmoothPf Topology
open LateralTheory LateralTheory.E LateralTheory.E.LeafSpreadSmoothAffSmPf

theorem LateralTheory.E.LeafSpreadSmoothAffSmPf.leafGenericSmooth_of (hS : LeafStalkDescend) : LeafGenericSmooth := by sorry
