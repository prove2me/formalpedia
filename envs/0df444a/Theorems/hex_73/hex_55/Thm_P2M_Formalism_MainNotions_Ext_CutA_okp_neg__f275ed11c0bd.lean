-- Prove2me | Theorems.hex_73.hex_55.Thm_P2M_Formalism_MainNotions_Ext_CutA_okp_neg__f275ed11c0bd
-- name    : P2M_Formalism_MainNotions_Ext_CutA_okp_neg__f275ed11c0bd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:01:47.593831+00:00
-- url     : https://prove2.me/theorems/7355bd75-c201-5b75-9619-465a610ad7c4
-- title:
--   P2 M Formalism Main Notions Ext Cut A okp neg  f275ed11c0bd: P2 M Formalism Main Notions Ext Cut A okp neg  f275ed11c0bd
-- statement:
--   The P2 M Formalism Main Notions Ext Cut A okp neg  f275ed11c0bd construction uses the P2 M Formalism Main Notions Ext Cut A okp neg  f275ed11c0bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/UnitTraceSumBounds/AdditionIdentityOfSigmaFormulaUnit.lean#L207-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/UnitTraceSumBounds/AdditionIdentityOfSigmaFormulaUnit.lean#L207-L215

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
variable (D : D7) {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p])

theorem P2M_Formalism_MainNotions_Ext_CutA_okp_neg__f275ed11c0bd (α : ℂ_[p] × ℂ_[p]) (hα : α ∈ OKp D lam) : -α ∈ OKp D lam := by sorry

alias «Formalism».«MainNotions».«Ext».«CutA».«okp_neg'» := P2M_Formalism_MainNotions_Ext_CutA_okp_neg__f275ed11c0bd
