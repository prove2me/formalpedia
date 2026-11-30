-- Prove2me | Theorems.hex_a6.hex_22.Thm_PI_UnitaryGroupMassFormula_CntFormula_epsilonDual_almost_all
-- name    : PI.UnitaryGroupMassFormula.CntFormula.epsilonDual_almost_all
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:29:56.873236+00:00
-- url     : https://prove2.me/theorems/a622b314-d1c2-52fa-bf25-0009d4883178
-- title:
--   Cnt Formula: epsilon Dual almost all
-- statement:
--   The Cnt Formula construction uses the epsilon Dual almost all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/GoodREp.lean#L80-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/GoodREp.lean#L80-L152

import Mathlib
import Definitions.hex_f4.hex_57.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_GoodRDiff
import Definitions.hex_5f.hex_88.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_GoodREp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula
open NumberField Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal IsDedekindDomain
open Classical ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem PI.UnitaryGroupMassFormula.CntFormula.epsilonDual_almost_all : EpDualCof := by sorry
