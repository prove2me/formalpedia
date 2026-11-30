-- Prove2me | Theorems.hex_ba.hex_ee.Thm_LateralTheory_E_LeafCoordsPointPf_LeafCoordsPoint_of
-- name    : LateralTheory.E.LeafCoordsPointPf.LeafCoordsPoint_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:53:16.524437+00:00
-- url     : https://prove2.me/theorems/baee7885-e552-5771-bd5e-4bddccecb91e
-- title:
--   Leaf Coords Point Pf: Leaf Coords Point of
-- statement:
--   The Leaf Coords Point Pf construction uses the Leaf Coords Point of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCoordsPointPfClear.lean#L40-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCoordsPointPfClear.lean#L40-L54

import Definitions.hex_ee.hex_8d.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPfNakH
import Definitions.hex_b3.hex_3f.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPointPfClear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open LateralTheory LateralTheory.E LateralTheory.E.LeafCoordsPointPf
open LateralTheory.E.LeafCoordsPf
open scoped Pointwise

theorem LateralTheory.E.LeafCoordsPointPf.LeafCoordsPoint_of (hLoc : LeafCoordsPointLoc) : LeafCoordsPoint := by sorry
