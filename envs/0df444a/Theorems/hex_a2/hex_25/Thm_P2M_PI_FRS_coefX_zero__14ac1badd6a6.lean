-- Prove2me | Theorems.hex_a2.hex_25.Thm_P2M_PI_FRS_coefX_zero__14ac1badd6a6
-- name    : P2M_PI_FRS_coefX_zero__14ac1badd6a6
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T23:37:56.856092+00:00
-- url     : https://prove2.me/theorems/a2257638-3d63-5fbf-9490-7c890affc9ec
-- title:
--   P2 M PI FRS coef X zero  14ac1badd6a6: P2 M PI FRS coef X zero  14ac1badd6a6
-- statement:
--   The P2 M PI FRS coef X zero  14ac1badd6a6 construction uses the P2 M PI FRS coef X zero  14ac1badd6a6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FlagScalarRelevance/CoefXOfMem.lean#L38-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FlagScalarRelevance/CoefXOfMem.lean#L38-L41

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

theorem P2M_PI_FRS_coefX_zero__14ac1badd6a6 (F : FlagG S r T) (k : Fin r) : F.coefX 0 k = 0 := by sorry

alias «PI».«FRS».«coefX_zero'» := P2M_PI_FRS_coefX_zero__14ac1badd6a6
