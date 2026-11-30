-- Prove2me | Theorems.hex_4b.hex_e9.Thm_LateralTheory_E_H2CurveOrder_LeafKumMuUnitsPf_LeafKumMuUnits_of
-- name    : LateralTheory.E.H2CurveOrder.LeafKumMuUnitsPf.LeafKumMuUnits_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T21:29:57.956733+00:00
-- url     : https://prove2.me/theorems/4be9973b-2f47-4a5a-87ac-2bb04a6d0801
-- title:
--   Leaf Kum Mu Units Pf: Leaf Kum Mu Units of
-- statement:
--   The Leaf Kum Mu Units Pf construction uses the Leaf Kum Mu Units of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/LeafKumMuUnitsPf.lean#L24-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/LeafKumMuUnitsPf.lean#L24-L28

import Definitions.hex_e0.hex_3f.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuPf
import Definitions.hex_ca.hex_a4.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuUnitsPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.E4
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder LateralTheory.E.H2CurveOrder.LeafKumMuUnitsPf

theorem LateralTheory.E.H2CurveOrder.LeafKumMuUnitsPf.LeafKumMuUnits_of (hM : LeafKumMuMap) (hI : LeafKumMuInj) (hS : LeafKumMuSurj) :
    LateralTheory.E.H2CurveOrder.LeafKumMuPf.LeafKumMuUnits := by sorry
