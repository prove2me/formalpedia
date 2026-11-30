-- Prove2me | Theorems.hex_72.hex_ed.Thm_PI_IwaMeasEx_AfT_sumsInt_mul
-- name    : PI.IwaMeasEx.AfT.sumsInt_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:44:05.332479+00:00
-- url     : https://prove2.me/theorems/72eda89d-03d2-5553-876b-2c7f6fc65354
-- title:
--   Af T: sums Int mul
-- statement:
--   The Af T construction uses the sums Int mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/T2SpaceFiniteAdelesExt.lean#L292-L306
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/T2SpaceFiniteAdelesExt.lean#L292-L306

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

theorem PI.IwaMeasEx.AfT.sumsInt_mul {x y : AEf I} (hx : x ∈ sumsInt I) (hy : y ∈ sumsInt I) : x * y ∈ sumsInt I := by sorry
