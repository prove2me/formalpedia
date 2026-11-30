-- Prove2me | Theorems.hex_5c.hex_8b.Thm_PI_CntNotPosW_det_Um
-- name    : PI.CntNotPosW.det_Um
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T03:44:53.981106+00:00
-- url     : https://prove2.me/theorems/5c8bb378-ec41-5773-9625-b995cedda8b2
-- title:
--   Cnt Not Pos W: det Um
-- statement:
--   The Cnt Not Pos W construction uses the det Um property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountPositivity/LeadingMinorFullEqProd.lean#L62-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountPositivity/LeadingMinorFullEqProd.lean#L62-L74

import Mathlib
import Definitions.hex_17.hex_8f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountPositivity_HermFormAnisotropicOrthSecond
import Definitions.hex_fb.hex_dc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountPositivity_LeadingMinorFullEqProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.CntNotPosW
open Matrix Formalism.BasicNotions Formalism.MainNotions.S
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable {S : HSpace E} {r : ℕ} {T T' : ℕ}

theorem PI.CntNotPosW.det_Um (F : FlagG S r (T : E)) (F' : FlagG S r (T' : E)) : (Um F F').det = 1 := by sorry
