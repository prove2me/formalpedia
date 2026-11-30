-- Prove2me | Theorems.hex_66.hex_57.Thm_LateralTheory_E_SpreadingOutSmoothness_LeafSpreadSmooth1_of
-- name    : LateralTheory.E.SpreadingOutSmoothness.LeafSpreadSmooth1_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:11:15.374579+00:00
-- url     : https://prove2.me/theorems/6657cc13-4da9-5259-a0b0-590426dc2daf
-- title:
--   Spreading Out Smoothness: Leaf Spread Smooth1 of
-- statement:
--   The Spreading Out Smoothness construction uses the Leaf Spread Smooth1 of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSpreadSmooth1Of.lean#L61-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSpreadSmooth1Of.lean#L61-L64

import Definitions.hex_d6.hex_5a.Def_Development_EtaleCohomology_EtaleSheaves_SpreadingOutQuasiFiniteness
import Definitions.hex_18.hex_70.Def_Development_EtaleCohomology_EtaleSheaves_LeafSpreadSmoothAffSmPf
import Mathlib
import Definitions.hex_c4.hex_5a.Def_Development_EtaleCohomology_EtaleSheaves_LeafSpreadSmooth1Of
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4 LateralTheory.E.LeafDescendVCut TensorProduct
open LateralTheory LateralTheory.E LateralTheory.E.SpreadingOutSmoothness

theorem LateralTheory.E.SpreadingOutSmoothness.LeafSpreadSmooth1_of (hB : LateralTheory.E.LeafSpreadSmoothPf.LeafSpreadRelDim) (hT : LeafStalkOfAlg) :
    LateralTheory.E.SpreadingOutQuasiFiniteness.LeafSpreadSmooth1 := by sorry
