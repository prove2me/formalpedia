-- Prove2me | Theorems.hex_98.hex_a1.Thm_LateralTheory_E_LeafCoordsPointResPf_LeafCoordsPointRes_of_leaves
-- name    : LateralTheory.E.LeafCoordsPointResPf.LeafCoordsPointRes_of_leaves
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T21:09:52.116127+00:00
-- url     : https://prove2.me/theorems/98a12b6a-962a-442c-b590-4342ab49cfec
-- title:
--   Leaf Coords Point Res Pf: Leaf Coords Point Res of leaves
-- statement:
--   The Leaf Coords Point Res Pf construction uses the Leaf Coords Point Res of leaves property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCoordsPointResPfY.lean#L87-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCoordsPointResPfY.lean#L87-L88

import Definitions.hex_35.hex_d9.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPointResPfNu
import Definitions.hex_f7.hex_81.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPointResPfY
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

theorem LateralTheory.E.LeafCoordsPointResPf.LeafCoordsPointRes_of_leaves (hQ : LeafResDimQe) (hK : LeafResKer) : LeafCoordsPointRes := by sorry
