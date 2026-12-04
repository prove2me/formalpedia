-- Prove2me | Theorems.hex_54.hex_d6.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_hA_sub_right
-- name    : PI.UnitaryDimensionFormula.unitaryCongruence.hA_sub_right
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T11:45:47.669748+00:00
-- url     : https://prove2.me/theorems/54d656e3-798f-57c3-b067-7215c3457f45
-- title:
--   unitary Congruence: h A sub right
-- statement:
--   The unitary Congruence construction uses the h A sub right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RankTwoDimensionFormula/FlagLevelCharacterEqPsiDivN.lean#L246-L248
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RankTwoDimensionFormula/FlagLevelCharacterEqPsiDivN.lean#L246-L248

import Mathlib
import Definitions.hex_0b.hex_22.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DimFormC
import Definitions.hex_10.hex_43.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_FlagLevelCharacterEqPsiDivN
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryDimensionFormula PI.UnitaryDimensionFormula.unitaryCongruence
open MeasureTheory NumberField Matrix Formalism.MainNotions.S Formalism.L2.SG.HidaSetting
open scoped TensorProduct
variable (I : AutInst)

theorem PI.UnitaryDimensionFormula.unitaryCongruence.hA_sub_right (u v w : VA I) : hA I u (v - w) = hA I u v - hA I u w := by sorry
