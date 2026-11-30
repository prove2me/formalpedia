-- Prove2me | Theorems.hex_58.hex_ce.Thm_PI_IwaMeasEx_AfT_sum_crd
-- name    : PI.IwaMeasEx.AfT.sum_crd
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:23:37.043785+00:00
-- url     : https://prove2.me/theorems/58cec237-d7f6-5e7d-a98f-b09235a7b75b
-- title:
--   Af T: sum crd
-- statement:
--   The Af T construction uses the sum crd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/T2SpaceFiniteAdelesExt.lean#L224-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/IwasawaMeasureExistence/T2SpaceFiniteAdelesExt.lean#L224-L234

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
variable {ι : Type} [Fintype ι] (b : Module.Basis ι I.F I.E)

theorem PI.IwaMeasEx.AfT.sum_crd (t : AEf I) : t = ∑ j, b j ⊗ₜ[I.F] crd I b j t := by sorry
