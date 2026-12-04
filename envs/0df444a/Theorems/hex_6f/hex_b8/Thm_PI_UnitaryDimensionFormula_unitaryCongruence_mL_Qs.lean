-- Prove2me | Theorems.hex_6f.hex_b8.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_mL_Qs
-- name    : PI.UnitaryDimensionFormula.unitaryCongruence.mL_Qs
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:46:43.695012+00:00
-- url     : https://prove2.me/theorems/6fb8e60e-63e0-52f2-a666-58d919e0f1a9
-- title:
--   unitary Congruence: m L Qs
-- statement:
--   The unitary Congruence construction uses the m L Qs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RankTwoDimensionFormula/FlagLevelCharacterEqPsiDivN.lean#L396-L403
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RankTwoDimensionFormula/FlagLevelCharacterEqPsiDivN.lean#L396-L403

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
variable (I : AutInst) (g : ℕ)

theorem PI.UnitaryDimensionFormula.unitaryCongruence.mL_Qs {f : VA I} (hf : f ∈ I.Lf) : mL I g ≤ Qs I g f := by sorry
