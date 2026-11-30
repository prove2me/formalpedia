-- Prove2me | Theorems.hex_cd.hex_0e.Thm_LateralTheory_E_H2CurveOrder_LeafKumMuInjPfGlue_LeafKumMuInj_of
-- name    : LateralTheory.E.H2CurveOrder.LeafKumMuInjPfGlue.LeafKumMuInj_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T21:56:07.352358+00:00
-- url     : https://prove2.me/theorems/cd0e8fab-7d95-5cde-bcda-4bbad985ad38
-- title:
--   Leaf Kum Mu Inj Pf Glue: Leaf Kum Mu Inj of
-- statement:
--   The Leaf Kum Mu Inj Pf Glue construction uses the Leaf Kum Mu Inj of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/LeafKumMuInjPfGlue.lean#L60-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/KummerSequence/LeafKumMuInjPfGlue.lean#L60-L61

import Definitions.hex_5d.hex_de.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuInjPf
import Definitions.hex_17.hex_35.Def_Development_EtaleCohomology_TateTwists_EtaleLocalPropertyBasicClosureProperties
import Definitions.hex_da.hex_a7.Def_Development_EtaleCohomology_EtaleSheaves_KummerSequence_LeafKumMuInjPfGlue
import Theorems.hex_62.hex_19.Thm_LateralTheory_E_H2CurveOrder_LeafKumMuInjPf_LeafKumMuInj_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.H2CurveOrder LateralTheory.E.H2CurveOrder.LeafKumMuInjPfGlue
open LateralTheory.E.H2CurveOrder.LeafKumMuInjPf

theorem LateralTheory.E.H2CurveOrder.LeafKumMuInjPfGlue.LeafKumMuInj_of (hL : TwLocGen) (hG : GmSep) : LateralTheory.E.H2CurveOrder.LeafKumMuUnitsPf.LeafKumMuInj := by sorry
