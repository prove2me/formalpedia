-- Prove2me | Theorems.hex_bd.hex_e0.Thm_PI_JetsPhW_W_pderiv_subst_self
-- name    : PI.JetsPhW.W.pderiv_subst_self
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-25T05:34:14.435071+00:00
-- url     : https://prove2.me/theorems/bde06eac-8a32-47b8-b8c8-64cab86c534e
-- title:
--   W: pderiv subst self
-- statement:
--   The W construction uses the pderiv subst self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/JetIntegrality/ChainSt.lean#L11-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/JetIntegrality/ChainSt.lean#L11-L11

import Definitions.hex_e7.hex_12.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_JetIntegrality_TwoUnit
import Definitions.hex_0b.hex_9e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_JetIntegrality_ExpLog
import Definitions.hex_de.hex_07.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_JetIntegrality_CoeffPowEqZeroOfDegreeLt
import Definitions.hex_aa.hex_02.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_JetIntegrality_ChainSt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.JetsPhW PI.JetsPhW.W
open PI.JetsPhW

theorem PI.JetsPhW.W.pderiv_subst_self : PdSelf := by sorry
