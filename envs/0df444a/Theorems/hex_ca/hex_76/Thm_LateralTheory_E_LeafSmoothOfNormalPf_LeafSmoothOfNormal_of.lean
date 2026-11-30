-- Prove2me | Theorems.hex_ca.hex_76.Thm_LateralTheory_E_LeafSmoothOfNormalPf_LeafSmoothOfNormal_of
-- name    : LateralTheory.E.LeafSmoothOfNormalPf.LeafSmoothOfNormal_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:52:33.473937+00:00
-- url     : https://prove2.me/theorems/ca76b18a-5981-56b8-a348-3bafe7ff7494
-- title:
--   Leaf Smooth Of Normal Pf: Leaf Smooth Of Normal of
-- statement:
--   The Leaf Smooth Of Normal Pf construction uses the Leaf Smooth Of Normal of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSmoothOfNormalPf.lean#L29-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafSmoothOfNormalPf.lean#L29-L33

import Definitions.hex_5c.hex_5e.Def_Development_EtaleCohomology_EtaleSheaves_LeafModelCurveCut
import Definitions.hex_5e.hex_be.Def_Development_EtaleCohomology_EtaleSheaves_LeafSmoothOfNormalPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4
open LateralTheory LateralTheory.E LateralTheory.E.LeafSmoothOfNormalPf

theorem LateralTheory.E.LeafSmoothOfNormalPf.LeafSmoothOfNormal_of (hA : LeafStalkSmoothClosed) (hB : LeafRelDimOne) :
    LateralTheory.E.LeafModelCurveCut.LeafSmoothOfNormal := by sorry
