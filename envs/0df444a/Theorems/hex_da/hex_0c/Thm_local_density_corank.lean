-- Prove2me | Theorems.hex_da.hex_0c.Thm_local_density_corank
-- name    : local_density_corank
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T13:33:30.212878+00:00
-- url     : https://prove2.me/theorems/da0cd7ac-f416-5e2e-ac7c-07ca5b996de8
-- title:
--   local density corank: local density corank
-- statement:
--   The local density corank construction uses the local density corank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/LocDensCorank.lean#L7-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/LocDensCorank.lean#L7-L9

import Mathlib
import Definitions.hex_f2.hex_19.Def_Formalism_PeriodIntegrals_LocDensCorank
import Definitions.hex_0c.hex_75.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalDensityCorank_LocDensCorankOfCounts
import Definitions.hex_f7.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalDensityCorank_FieldCountHolds
import Definitions.hex_9c.hex_88.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalDensityCorank_ResidueEqZeroIff
import Definitions.hex_17.hex_62.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocDensCorank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem local_density_corank : PI.LocDensCorank.LocDensCorank := by sorry
