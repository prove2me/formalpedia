-- Prove2me | Theorems.hex_78.hex_71.Thm_Formalism_MainNotions_Ext_CutA_okp_norm_le
-- name    : Formalism.MainNotions.Ext.CutA.okp_norm_le
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T13:40:53.574603+00:00
-- url     : https://prove2.me/theorems/7871c1fd-581d-57c1-bb8b-daa973e80b1c
-- title:
--   Cut A: okp norm le
-- statement:
--   The Cut A construction uses the okp norm le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/UnitTraceSumBounds/AdditionIdentityOfSigmaFormulaUnit.lean#L171-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/GlobalRankLatticeProofs/UnitTraceSumBounds/AdditionIdentityOfSigmaFormulaUnit.lean#L171-L186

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

theorem Formalism.MainNotions.Ext.CutA.okp_norm_le (α : ℂ_[p] × ℂ_[p]) (hα : α ∈ OKp D lam) : ‖α.1‖ ≤ 1 ∧ ‖α.2‖ ≤ 1 := by sorry
