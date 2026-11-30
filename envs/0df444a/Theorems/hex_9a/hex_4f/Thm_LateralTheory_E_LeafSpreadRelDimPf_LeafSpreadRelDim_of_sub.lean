-- Prove2me | Theorems.hex_9a.hex_4f.Thm_LateralTheory_E_LeafSpreadRelDimPf_LeafSpreadRelDim_of_sub
-- name    : LateralTheory.E.LeafSpreadRelDimPf.LeafSpreadRelDim_of_sub
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:08:56.485457+00:00
-- url     : https://prove2.me/theorems/9a4f5113-803e-5a87-b553-b71290ab3d10
-- title:
--   Leaf Spread Rel Dim Pf: Leaf Spread Rel Dim of sub
-- statement:
--   The Leaf Spread Rel Dim Pf construction uses the Leaf Spread Rel Dim of sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSpreadRelDimPf.lean#L28-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSpreadRelDimPf.lean#L28-L69

import Definitions.hex_f2.hex_26.Def_Development_EtaleCohomology_EtaleSheaves_LeafSpreadSmoothPf
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_a9.hex_e4.Def_Development_EtaleCohomology_EtaleSheaves_LeafSpreadRelDimPf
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
  LateralTheory.E.LeafPropsDescendPf LateralTheory.E.LeafPropsDescendPf.Split LateralTheory.E.LeafSpreadSmoothPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafSpreadRelDimPf

theorem LateralTheory.E.LeafSpreadRelDimPf.LeafSpreadRelDim_of_sub (hA : LeafRelDimAtImage) (hB : LeafGenericOpenSpread) : LeafSpreadRelDim := by sorry
