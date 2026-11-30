-- Prove2me | Theorems.hex_98.hex_94.Thm_PI_UnitaryGroupMassFormula_CntFormula_R6_jordan_decomposition_exists
-- name    : PI.UnitaryGroupMassFormula.CntFormula.R6.jordan_decomposition_exists
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:54:26.666679+00:00
-- url     : https://prove2.me/theorems/98948766-9ae3-5f21-a34d-c3c47c79525f
-- title:
--   R6: jordan decomposition exists
-- statement:
--   The R6 construction uses the jordan decomposition exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/JordanDecompositionExists.lean#L78-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/JordanDecompositionExists.lean#L78-L82

import Mathlib
import Definitions.hex_ed.hex_13.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_NormMMOfJD
import Definitions.hex_04.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_JordanSplittingExists
import Definitions.hex_c7.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_JordanDecompositionExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.R6

theorem PI.UnitaryGroupMassFormula.CntFormula.R6.jordan_decomposition_exists : JordanExists := by sorry
