-- Prove2me | Theorems.hex_a1.hex_99.Thm_PI_NGStepBBW_local_orbit_isOpen
-- name    : PI.NGStepBBW.local_orbit_isOpen
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:44:34.078954+00:00
-- url     : https://prove2.me/theorems/a199bae4-7e63-56b1-895f-463a4a0f76a2
-- title:
--   NGStep BBW: local orbit is Open
-- statement:
--   The NGStep BBW construction uses the local orbit is Open property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DualCountBound/HaarIdx.lean#L278-L278
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DualCountBound/HaarIdx.lean#L278-L278

import Definitions.hex_d5.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DualCountBound_IsOpenLocO
import Definitions.hex_72.hex_5b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DualCountBound_HaarIdx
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
open ValuativeRel MeasureTheory
open PI PI.NGStepBBW
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG Formalism.L2.SG.NGDict

theorem PI.NGStepBBW.local_orbit_isOpen : LocOOpen := by sorry
