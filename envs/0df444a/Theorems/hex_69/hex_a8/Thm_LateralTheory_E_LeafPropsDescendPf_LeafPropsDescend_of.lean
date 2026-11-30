-- Prove2me | Theorems.hex_69.hex_a8.Thm_LateralTheory_E_LeafPropsDescendPf_LeafPropsDescend_of
-- name    : LateralTheory.E.LeafPropsDescendPf.LeafPropsDescend_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:56:38.859335+00:00
-- url     : https://prove2.me/theorems/69a82fb4-ab30-5289-a520-ae909bbea99d
-- title:
--   Leaf Props Descend Pf: Leaf Props Descend of
-- statement:
--   The Leaf Props Descend Pf construction uses the Leaf Props Descend of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PropertyDescent.lean#L26-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PropertyDescent.lean#L26-L42

import Definitions.hex_5b.hex_66.Def_Development_EtaleCohomology_EtaleSheaves_LeafDescendChainPf
import Definitions.hex_42.hex_6b.Def_Development_EtaleCohomology_EtaleSheaves_PropertyDescent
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
open LateralTheory LateralTheory.E LateralTheory.E.LeafPropsDescendPf

theorem LateralTheory.E.LeafPropsDescendPf.LeafPropsDescend_of (hS : LeafSpreadOne) (hB : LeafBaseChangePre) : LeafPropsDescend := by sorry
