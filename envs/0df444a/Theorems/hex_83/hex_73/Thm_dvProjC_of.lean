-- Prove2me | Theorems.hex_83.hex_73.Thm_dvProjC_of
-- name    : dvProjC_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T11:18:06.63635+00:00
-- url     : https://prove2.me/theorems/83736e80-755d-55df-919f-290799eb8cf6
-- title:
--   dv Proj C of: dv Proj C of
-- statement:
--   The dv Proj C of construction uses the dv Proj C of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/DvProjC.lean#L7-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/OrbitalBoundsConclusion/DvProjC.lean#L7-L7

import Mathlib
import Definitions.hex_8f.hex_89.Def_Formalism_PeriodIntegrals_DivisionRowsRationalLattice
import Definitions.hex_95.hex_dd.Def_Formalism_PeriodIntegrals_IdxCalc
import Definitions.hex_a1.hex_b8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PowerSpans_SpanPowSmul
import Definitions.hex_0f.hex_68.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DvIdxCalc
import Definitions.hex_99.hex_c9.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_DvProjC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem dvProjC_of (h : PI.Dv.IdxCalc) : PI.Dv.ProjC := by sorry
