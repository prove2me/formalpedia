-- Prove2me | Theorems.hex_cf.hex_ee.Thm_LateralTheory_E_H2CurveOrder_LeafKumMuSurjPf_LeafKumMuSurjLoc_of
-- name    : LateralTheory.E.H2CurveOrder.LeafKumMuSurjPf.LeafKumMuSurjLoc_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T21:31:16.605079+00:00
-- url     : https://prove2.me/theorems/cfee08c7-ae5a-5d78-b44f-59575561f596
-- title:
--   Leaf Kum Mu Surj Pf: Leaf Kum Mu Surj Loc of
-- statement:
--   The Leaf Kum Mu Surj Pf construction uses the Leaf Kum Mu Surj Loc of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/LeafKumMuSurjPf.lean#L57-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/LeafKumMuSurjPf.lean#L57-L68

import Definitions.hex_ca.hex_a4.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuUnitsPf
import Definitions.hex_3c.hex_c8.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuSurjPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4 LateralTheory.E.H2CurveOrder.LeafKumMuUnitsPf
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder LateralTheory.E.H2CurveOrder.LeafKumMuSurjPf

theorem LateralTheory.E.H2CurveOrder.LeafKumMuSurjPf.LeafKumMuSurjLoc_of (hU' : LeafKumMuSurjUnit) (hR : LeafKumMuSurjRoot) : LeafKumMuSurjLoc := by sorry
