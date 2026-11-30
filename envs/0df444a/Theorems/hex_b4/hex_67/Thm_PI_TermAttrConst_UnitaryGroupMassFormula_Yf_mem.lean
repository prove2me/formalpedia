-- Prove2me | Theorems.hex_b4.hex_67.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_Yf_mem
-- name    : PI.TermAttrConst.UnitaryGroupMassFormula.Yf_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:50:05.059527+00:00
-- url     : https://prove2.me/theorems/b467840d-e5d0-5b2f-af0e-ba000ab1ab93
-- title:
--   Unitary Group Mass Formula: Yf mem
-- statement:
--   The Unitary Group Mass Formula construction uses the Yf mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermAttractorConstant/SpanFrameLtSucc.lean#L139-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermAttractorConstant/SpanFrameLtSucc.lean#L139-L153

import Mathlib
import Definitions.hex_09.hex_80.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_LeadMinorEMulUpper
import Definitions.hex_65.hex_05.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_SpanFrameLtSucc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.TermAttrConst PI.TermAttrConst.UnitaryGroupMassFormula
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef PI.DCRelEquiv PI.DCRelEquiv.UnitaryGroupMassFormula
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}

theorem PI.TermAttrConst.UnitaryGroupMassFormula.Yf_mem (F : FlagG S r T) {Y : S.V →ₗ[E] S.V} (hY : Y ∈ F.LieN) (i : Fin r) :
    Y (F.fvec i.succ) ∈ F.Xa (i.1 + 1) := by sorry
