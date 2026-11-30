-- Prove2me | Theorems.hex_a7.hex_c3.Thm_LateralTheory_E_LeafCoordsPointResPf_LeafResKer_of
-- name    : LateralTheory.E.LeafCoordsPointResPf.LeafResKer_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T21:09:26.108118+00:00
-- url     : https://prove2.me/theorems/a7c3c37a-d04f-58cf-b00f-e0512a07d8e8
-- title:
--   Leaf Coords Point Res Pf: Leaf Res Ker of
-- statement:
--   The Leaf Coords Point Res Pf construction uses the Leaf Res Ker of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafResKerPf.lean#L8-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafResKerPf.lean#L8-L51

import Definitions.hex_f7.hex_81.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPointResPfY
import Definitions.hex_d5.hex_87.Def_Development_EtaleCohomology_EtaleSheaves_LeafResKerPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory LateralTheory.E LateralTheory.E.LeafCoordsPointResPf
open LateralTheory.E.LeafCoordsPf LateralTheory.E.LeafCoordsPointPf
open scoped TensorProduct

theorem LateralTheory.E.LeafCoordsPointResPf.LeafResKer_of : LeafResKer := by sorry
