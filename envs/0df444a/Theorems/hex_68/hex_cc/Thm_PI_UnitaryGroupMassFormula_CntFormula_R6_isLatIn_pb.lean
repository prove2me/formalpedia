-- Prove2me | Theorems.hex_68.hex_cc.Thm_PI_UnitaryGroupMassFormula_CntFormula_R6_isLatIn_pb
-- name    : PI.UnitaryGroupMassFormula.CntFormula.R6.isLatIn_pb
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:53:58.343202+00:00
-- url     : https://prove2.me/theorems/68cc5d6a-6672-5e94-b6e4-67a1119eac5e
-- title:
--   R6: is Lat In pb
-- statement:
--   The R6 construction uses the is Lat In pb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/JordanDecompositionExists.lean#L31-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/JordanDecompositionExists.lean#L31-L74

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
variable {K V ι : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] [Fintype ι] [DecidableEq ι]

theorem PI.UnitaryGroupMassFormula.CntFormula.R6.isLatIn_pb (x : ι → V) (𝔞 : ι → FractionalIdeal (nonZeroDivisors (𝓞 K)) K) (hne : ∀ i, 𝔞 i ≠ 0) :
    Formalism.L2.SG.Pf.Cnt.IsLatIn (Submodule.span K (Set.range x)) (pbLat x 𝔞) := by sorry
