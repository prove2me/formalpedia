-- Prove2me | Theorems.hex_cc.hex_83.Thm_P2M_Formalism_MainNotions_Ext_CutA_cube_of__fb89ff1b59fa
-- name    : P2M_Formalism_MainNotions_Ext_CutA_cube_of__fb89ff1b59fa
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T05:50:07.704659+00:00
-- url     : https://prove2.me/theorems/cc836292-2033-593b-82f7-b1cff477cdb2
-- title:
--   P2 M Formalism Main Notions Ext Cut A cube of  fb89ff1b59fa: P2 M Formalism Main Notions Ext Cut A cube of  fb89ff1b59fa
-- statement:
--   The P2 M Formalism Main Notions Ext Cut A cube of  fb89ff1b59fa construction uses the P2 M Formalism Main Notions Ext Cut A cube of  fb89ff1b59fa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/UnitTraceSumBounds/AdditionIdentityOfSigmaFormulaUnit.lean#L600-L602
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/UnitTraceSumBounds/AdditionIdentityOfSigmaFormulaUnit.lean#L600-L602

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

theorem P2M_Formalism_MainNotions_Ext_CutA_cube_of__fb89ff1b59fa (HE : CubeOfTwoIdentities) (H31 : UnitTraceSumSecondBound) (HC2 : CubeIdentityFromAdditionFormula) (H31' : LemmaThreeOneThird) (HC3 : Cube3OfDet) (D : D7)
    (hQ : PAdicSigmaAdditionFormula D) (hQd : PAdicFrobeniusStickelberger D) (ha : addInt D) : cube D := by sorry

alias «Formalism».«MainNotions».«Ext».«CutA».«cube_of'» := P2M_Formalism_MainNotions_Ext_CutA_cube_of__fb89ff1b59fa
