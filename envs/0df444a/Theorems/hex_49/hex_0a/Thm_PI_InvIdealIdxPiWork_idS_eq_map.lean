-- Prove2me | Theorems.hex_49.hex_0a.Thm_PI_InvIdealIdxPiWork_idS_eq_map
-- name    : PI.InvIdealIdxPiWork.idS_eq_map
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T08:29:50.484468+00:00
-- url     : https://prove2.me/theorems/490a135b-815f-4942-9eef-23ebade538bc
-- title:
--   Inv Ideal Idx Pi Work: id S eq map
-- statement:
--   The Inv Ideal Idx Pi Work construction uses the id S eq map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/InvertibleIdealIndex/SubmodulePiToAddSubgroup.lean#L41-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/InvertibleIdealIndex/SubmodulePiToAddSubgroup.lean#L41-L45

import Mathlib
import Definitions.hex_ef.hex_2d.Def_Formalism_PeriodIntegrals_InvIdealIdxPi
import Definitions.hex_c4.hex_d3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InvertibleIdealIndex_SubmodulePiToAddSubgroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.InvIdealIdxPiWork
open NumberField nonZeroDivisors
variable {E : Type} [Field E] [NumberField E]

theorem PI.InvIdealIdxPiWork.idS_eq_map (I : Ideal (𝓞 E)) :
    idS I = I.toAddSubgroup.map (algebraMap (𝓞 E) E).toAddMonoidHom := by sorry
