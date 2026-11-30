-- Prove2me | Theorems.hex_b2.hex_45.Thm_LateralTheory_E_LeafCoordsPointPf_LeafCoordsPointLoc_of
-- name    : LateralTheory.E.LeafCoordsPointPf.LeafCoordsPointLoc_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:58:28.484285+00:00
-- url     : https://prove2.me/theorems/b24572f3-4a8f-435a-a355-e1943a6f4195
-- title:
--   Leaf Coords Point Pf: Leaf Coords Point Loc of
-- statement:
--   The Leaf Coords Point Pf construction uses the Leaf Coords Point Loc of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCoordsPointPf.lean#L42-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafCoordsPointPf.lean#L42-L57

import Definitions.hex_b3.hex_3f.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPointPfClear
import Definitions.hex_18.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSmoothOfDefectZero
import Definitions.hex_d7.hex_ca.Def_Development_EtaleCohomology_EtaleSheaves_LeafCoordsPointPf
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
open scoped Pointwise TensorProduct

theorem LateralTheory.E.LeafCoordsPointPf.LeafCoordsPointLoc_of (hR : LeafCoordsPointRes) : LeafCoordsPointLoc := by sorry
