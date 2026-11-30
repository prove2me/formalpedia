-- Prove2me | Theorems.hex_62.hex_19.Thm_LateralTheory_E_H2CurveOrder_LeafKumMuInjPf_LeafKumMuInj_of
-- name    : LateralTheory.E.H2CurveOrder.LeafKumMuInjPf.LeafKumMuInj_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T21:31:58.639619+00:00
-- url     : https://prove2.me/theorems/62195e53-d4a5-5df4-9bc2-296db9c66870
-- title:
--   Leaf Kum Mu Inj Pf: Leaf Kum Mu Inj of
-- statement:
--   The Leaf Kum Mu Inj Pf construction uses the Leaf Kum Mu Inj of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/LeafKumMuInjPf.lean#L67-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/LeafKumMuInjPf.lean#L67-L88

import Definitions.hex_ca.hex_a4.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuUnitsPf
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_5d.hex_de.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuInjPf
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
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder LateralTheory.E.H2CurveOrder.LeafKumMuInjPf

theorem LateralTheory.E.H2CurveOrder.LeafKumMuInjPf.LeafKumMuInj_of (hL : TwLocGen) (hG : GmSep) (hA : CycPow) (hE : EmptySec) :
    LateralTheory.E.H2CurveOrder.LeafKumMuUnitsPf.LeafKumMuInj := by sorry
