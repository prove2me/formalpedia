-- Prove2me | Theorems.hex_6d.hex_77.Thm_PI_UnitaryGroupMassFormula_CntFormula_tuple_short
-- name    : PI.UnitaryGroupMassFormula.CntFormula.tuple_short
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:56:05.106134+00:00
-- url     : https://prove2.me/theorems/6d771d03-d639-59db-8cd6-22c837b9a199
-- title:
--   Cnt Formula: tuple short
-- statement:
--   The Cnt Formula construction uses the tuple short property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/LocalModelsSplitCofinite.lean#L48-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/LocalModelsSplitCofinite.lean#L48-L53

import Mathlib
import Definitions.hex_3f.hex_f6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_DensMultOf
import Definitions.hex_c8.hex_dd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_DensExact
import Definitions.hex_f8.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_LocalModelsSplitCofinite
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

theorem PI.UnitaryGroupMassFormula.CntFormula.tuple_short (D : Formalism.BasicNotions.D7) : 2 * (D.R.rS + 1) + 1 ≤ D.R.r := by sorry
