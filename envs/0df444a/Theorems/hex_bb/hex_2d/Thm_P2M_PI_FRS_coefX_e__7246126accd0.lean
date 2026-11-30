-- Prove2me | Theorems.hex_bb.hex_2d.Thm_P2M_PI_FRS_coefX_e__7246126accd0
-- name    : P2M_PI_FRS_coefX_e__7246126accd0
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T19:49:11.892871+00:00
-- url     : https://prove2.me/theorems/bb2dabb3-b0ab-5192-a538-dbf7dc6d6673
-- title:
--   P2 M PI FRS coef X e  7246126accd0: P2 M PI FRS coef X e  7246126accd0
-- statement:
--   The P2 M PI FRS coef X e  7246126accd0 construction uses the P2 M PI FRS coef X e  7246126accd0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FlagScalarRelevance/CoefXOfMem.lean#L34-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FlagScalarRelevance/CoefXOfMem.lean#L34-L36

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

theorem P2M_PI_FRS_coefX_e__7246126accd0 (F : FlagG S r T) (j k : Fin r) :
    F.coefX (F.e j) k = if j = k then 1 else 0 := by sorry

alias «PI».«FRS».«coefX_e'» := P2M_PI_FRS_coefX_e__7246126accd0
