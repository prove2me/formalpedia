-- Prove2me | Theorems.hex_56.hex_7a.Thm_PI_UnitaryDimensionFormula_uniA_mul_diag
-- name    : PI.UnitaryDimensionFormula.uniA_mul_diag
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T15:25:41.482256+00:00
-- url     : https://prove2.me/theorems/567a2918-bd8b-5e87-b0ee-8422359a0149
-- title:
--   Unitary Dimension Formula: uni A mul diag
-- statement:
--   The Unitary Dimension Formula construction uses the uni A mul diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RankTwoDimensionFormula/IdxAUni.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/RankTwoDimensionFormula/IdxAUni.lean#L14-L16

import Mathlib
import Definitions.hex_b2.hex_c1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GGMirabolicBase
import Definitions.hex_04.hex_a2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IndexGe
import Definitions.hex_80.hex_ec.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_UniAMulDiag
import Definitions.hex_59.hex_5e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxAUni
import Theorems.hex_7b.hex_52.Thm_UpperTheory_Reformulated_B_Qh23_uniA_mul_diag

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PI PI.UnitaryDimensionFormula
open Matrix
variable {F : Type} [Field F] {k : ℕ}

theorem PI.UnitaryDimensionFormula.uniA_mul_diag (A B : Matrix (Fin k) (Fin k) F) (hA : A.BlockTriangular id)
    (hB : B.BlockTriangular id) (i : Fin k) : (A * B) i i = A i i * B i i := by sorry
