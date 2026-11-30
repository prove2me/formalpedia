-- Prove2me | Theorems.hex_8d.hex_91.Thm_LateralTheory_E_LeafSpreadSeparatedPf_separated_base_change_iff_diagonal_closed_immersion_holds
-- name    : LateralTheory.E.LeafSpreadSeparatedPf.separated_base_change_iff_diagonal_closed_immersion_holds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:09:41.173251+00:00
-- url     : https://prove2.me/theorems/8d91f104-d7d0-58c2-b831-515f5627c136
-- title:
--   Leaf Spread Separated Pf: separated base change iff diagonal closed immersion holds
-- statement:
--   The Leaf Spread Separated Pf construction uses the separated base change iff diagonal closed immersion holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSpreadSeparatedPf.lean#L42-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSpreadSeparatedPf.lean#L42-L55

import Definitions.hex_c8.hex_ed.Def_Development_EtaleCohomology_EtaleSheaves_LeafSpreadProperPf
import Definitions.hex_3c.hex_b7.Def_Development_EtaleCohomology_EtaleSheaves_LeafSpreadSeparatedPf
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
  LateralTheory.E.LeafPropsDescendPf
open LateralTheory LateralTheory.E LateralTheory.E.LeafSpreadSeparatedPf

theorem LateralTheory.E.LeafSpreadSeparatedPf.separated_base_change_iff_diagonal_closed_immersion_holds : LeafDiagBC := by sorry
