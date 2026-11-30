-- Prove2me | Theorems.hex_65.hex_67.Thm_PI_FRS_Xa_le_X
-- name    : PI.FRS.Xa_le_X
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T19:53:25.695151+00:00
-- url     : https://prove2.me/theorems/656737ab-8f4a-4031-b1c4-ac3f8dcfb44f
-- title:
--   FRS: Xa le X
-- statement:
--   The FRS construction uses the Xa le X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FlagScalarRelevance/CoefXOfMem.lean#L43-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FlagScalarRelevance/CoefXOfMem.lean#L43-L45

import Mathlib
import Definitions.hex_9c.hex_22.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagScalarRelevance_DualExists
import Definitions.hex_38.hex_91.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagScalarRelevance_CoefXOfMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.FRS
open NumberField Formalism.BasicNotions Formalism.MainNotions.S
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}

theorem PI.FRS.Xa_le_X (F : FlagG S r T) (a : ℕ) : F.Xa a ≤ F.X := by sorry
