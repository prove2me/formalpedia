-- Prove2me | Theorems.hex_6e.hex_ff.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_massConst_unique_one
-- name    : PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.massConst_unique_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:56:06.957344+00:00
-- url     : https://prove2.me/theorems/6effbd00-7de0-5558-be47-8542cb3930aa
-- title:
--   Rows Mass W: mass Const unique one
-- statement:
--   The Rows Mass W construction uses the mass Const unique one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/MassConstUniqueOne.lean#L61-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/MassConstUniqueOne.lean#L61-L70

import Mathlib
import Definitions.hex_bb.hex_45.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_StepsR
import Definitions.hex_b8.hex_6c.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_SiegelMassRatioOfLI
import Definitions.hex_3f.hex_ff.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_MassConstUniqueOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal Formalism.L2.SG.Pf.Cnt
open Classical
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
open Formalism.HermitianLattices.Ext.L3
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {K F : Type} [Field K] [NumberField K] [StarRing K] [Field F] [NumberField F] [Algebra F K]

theorem PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.massConst_unique_one (hK : Formalism.HermitianLatticesTheory.IsCMUnram K) (hF : IsFixF K F) {c c' : ℝ}
    (hc : MassConst K F 1 c) (hc' : MassConst K F 1 c') : c = c' := by sorry
