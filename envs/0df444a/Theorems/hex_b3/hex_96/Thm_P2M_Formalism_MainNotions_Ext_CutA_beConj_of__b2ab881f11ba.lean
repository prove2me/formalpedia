-- Prove2me | Theorems.hex_b3.hex_96.Thm_P2M_Formalism_MainNotions_Ext_CutA_beConj_of__b2ab881f11ba
-- name    : P2M_Formalism_MainNotions_Ext_CutA_beConj_of__b2ab881f11ba
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T16:18:05.752865+00:00
-- url     : https://prove2.me/theorems/b3967c7f-4f52-5efc-81cf-b8df9deb7323
-- title:
--   P2 M Formalism Main Notions Ext Cut A be Conj of  b2ab881f11ba: P2 M Formalism Main Notions Ext Cut A be Conj of  b2ab881f11ba
-- statement:
--   The P2 M Formalism Main Notions Ext Cut A be Conj of  b2ab881f11ba construction uses the P2 M Formalism Main Notions Ext Cut A be Conj of  b2ab881f11ba property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/UnitTraceSumBounds/AdditionIdentityOfSigmaFormulaUnit.lean#L519-L521
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/UnitTraceSumBounds/AdditionIdentityOfSigmaFormulaUnit.lean#L519-L521

import Definitions.hex_18.hex_d5.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_OkpUnitsDense
import Definitions.hex_35.hex_44.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_AdditionIdentityOfSigmaFormula
import Definitions.hex_69.hex_ff.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_StmtEndIntWHolds
import Definitions.hex_4f.hex_83.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_StmtTransInvHolds
import Definitions.hex_4a.hex_4b.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_AdditionIdentityOfSigmaFormulaUnit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.Ext Formalism.MainNotions.Ext.CutA
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.MainNotions.Ext NumberField

theorem P2M_Formalism_MainNotions_Ext_CutA_beConj_of__b2ab881f11ba (H : BeConjOfNorm) (D : D7) (he : endInt D) (ha : addInt D) (hn : phNorm D) (hB : beBiadd D) :
    beConj D := by sorry

alias «Formalism».«MainNotions».«Ext».«CutA».«beConj_of'» := P2M_Formalism_MainNotions_Ext_CutA_beConj_of__b2ab881f11ba
