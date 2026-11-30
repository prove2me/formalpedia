-- Prove2me | Theorems.hex_54.hex_5e.Thm_Formalism_L2_Th1_B_first_level_all_formal_groups
-- name    : Formalism.L2.Th1.B.first_level_all_formal_groups
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:07:43.316335+00:00
-- url     : https://prove2.me/theorems/545e6d95-f9b4-51aa-bcd5-711c1c327f6b
-- title:
--   B: first level all formal groups
-- statement:
--   The B construction uses the first level all formal groups property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/FrobeniusFibreCurves/FinalD.lean#L23-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/FrobeniusFibreCurves/FinalD.lean#L23-L23

import Definitions.hex_13.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_BridgeTwoMore
import Definitions.hex_70.hex_c2.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalC
import Definitions.hex_bc.hex_f6.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_XTwoDvdOfRestrictThirdZero
import Definitions.hex_22.hex_3a.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_Wp3ApplyEqSqMulSubSqMul
import Definitions.hex_2d.hex_03.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_RealAdelicInertTransportTypeFormsEqAlt
import Definitions.hex_8e.hex_e6.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_ConstantCoeffLawWithInverseThree
import Definitions.hex_bd.hex_20.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_FirstLevelOfThreeVarParallelogram
import Definitions.hex_52.hex_ac.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_CurveCocycleIntegralAllResidues
import Definitions.hex_df.hex_89.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalD
import Theorems.hex_3a.hex_29.Thm_Formalism_L2_Th1_A_bridgeCurve
import Theorems.hex_76.hex_99.Thm_Formalism_L2_Th1_A_bridgeCurve3
import Theorems.hex_f7.hex_51.Thm_Formalism_L2_Th1_A_bridgeLaw
import Theorems.hex_06.hex_19.Thm_Formalism_L2_Th1_A_bridgeWp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.B
open Formalism.L2.Th1.A (bridgeWp bridgeLaw bridgeCurve bridgeCurve3)

theorem Formalism.L2.Th1.B.first_level_all_formal_groups : LogSigmaPullbackCocycleJets := by sorry
