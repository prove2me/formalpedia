-- Prove2me | Theorems.hex_68.hex_b6.Thm_PI_IwaMeasEx_AfT_hasBasis_nhds_zero_tAf
-- name    : PI.IwaMeasEx.AfT.hasBasis_nhds_zero_tAf
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:26:28.720299+00:00
-- url     : https://prove2.me/theorems/68b653f0-f897-415d-b95a-5437d3a90d52
-- title:
--   Af T: has Basis nhds zero t Af
-- statement:
--   The Af T construction uses the has Basis nhds zero t Af property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/T2SpaceFiniteAdelesExt.lean#L203-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/T2SpaceFiniteAdelesExt.lean#L203-L205

import Definitions.hex_9c.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_SecondCountableOfOpenSubgroups
import Definitions.hex_96.hex_7e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IwasawaMeasureExistence_T2SpaceFiniteAdelesExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.IwaMeasEx PI.IwaMeasEx.AfT
open NumberField IsDedekindDomain Matrix Topology Filter
open scoped TensorProduct
open Formalism.MainNotions.S
variable (I : AutInst)

theorem PI.IwaMeasEx.AfT.hasBasis_nhds_zero_tAf :
    HasBasis (@nhds (AEf I) (tAf I) 0) (fun _ => True) fun k => (bas I k : Set (AEf I)) := by sorry
