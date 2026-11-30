-- Prove2me | Theorems.hex_94.hex_43.Thm_PI_LocHerm_OProj_nonSqCase
-- name    : PI.LocHerm.OProj.nonSqCase
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T23:22:09.342655+00:00
-- url     : https://prove2.me/theorems/9443a5ad-4a9a-4b0f-8c1f-30a725126aac
-- title:
--   OProj: non Sq Case
-- statement:
--   The OProj construction uses the non Sq Case property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalOrderProjection/IsFieldOfNonsq.lean#L58-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LocalOrderProjection/IsFieldOfNonsq.lean#L58-L107

import Mathlib
import Definitions.hex_9d.hex_49.Def_Formalism_PeriodIntegrals_LocHerm
import Definitions.hex_99.hex_a8.Def_Formalism_PeriodIntegrals_AlgebraMapMemO
import Definitions.hex_41.hex_b0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalOrderProjection_LocOProjOf
import Definitions.hex_44.hex_05.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalOrderProjection_IsFieldOfNonsq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
open Formalism.MainNotions.S.Loc
open PI PI.LocHerm PI.LocHerm.OProj

theorem PI.LocHerm.OProj.nonSqCase : NonSqCase := by sorry
