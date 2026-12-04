-- Prove2me | Theorems.hex_93.hex_39.Thm_P2M_Formalism_MainNotions_Ext_CutA_splitZero_of__e05cf770f73f
-- name    : P2M_Formalism_MainNotions_Ext_CutA_splitZero_of__e05cf770f73f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:00:53.18326+00:00
-- url     : https://prove2.me/theorems/93393115-9e5e-5812-9811-5f1f1029bf58
-- title:
--   P2 M Formalism Main Notions Ext Cut A split Zero of  e05cf770f73f: P2 M Formalism Main Notions Ext Cut A split Zero of  e05cf770f73f
-- statement:
--   The P2 M Formalism Main Notions Ext Cut A split Zero of  e05cf770f73f construction uses the P2 M Formalism Main Notions Ext Cut A split Zero of  e05cf770f73f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/UnitTraceSumBounds/AdditionIdentityOfSigmaFormulaUnit.lean#L523-L525
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/UnitTraceSumBounds/AdditionIdentityOfSigmaFormulaUnit.lean#L523-L525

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

theorem P2M_Formalism_MainNotions_Ext_CutA_splitZero_of__e05cf770f73f (H : SplitZeroG) (D : D7) (he : endInt D) (ha : addInt D) (hn : phNorm D)
    (hb : beConj D) (hB : beBiadd D) : splitZero D := by sorry

alias «Formalism».«MainNotions».«Ext».«CutA».«splitZero_of'» := P2M_Formalism_MainNotions_Ext_CutA_splitZero_of__e05cf770f73f
