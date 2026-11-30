-- Prove2me | Theorems.hex_93.hex_8c.Thm_LateralTheory_E_H2CurveOrder_LeafKumMuSurjPf_LeafKumMuSurj_of
-- name    : LateralTheory.E.H2CurveOrder.LeafKumMuSurjPf.LeafKumMuSurj_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T21:31:23.514954+00:00
-- url     : https://prove2.me/theorems/938cac2c-253c-50ff-b427-2720a340cb3f
-- title:
--   Leaf Kum Mu Surj Pf: Leaf Kum Mu Surj of
-- statement:
--   The Leaf Kum Mu Surj Pf construction uses the Leaf Kum Mu Surj of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/LeafKumMuSurjPf.lean#L70-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/LeafKumMuSurjPf.lean#L70-L81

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

theorem LateralTheory.E.H2CurveOrder.LeafKumMuSurjPf.LeafKumMuSurj_of (hL : LeafKumMuSurjLoc) (hI : LeafKumMuSurjInj) : LeafKumMuSurj := by sorry
