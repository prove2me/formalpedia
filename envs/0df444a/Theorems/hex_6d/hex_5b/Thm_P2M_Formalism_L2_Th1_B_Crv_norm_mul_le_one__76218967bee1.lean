-- Prove2me | Theorems.hex_6d.hex_5b.Thm_P2M_Formalism_L2_Th1_B_Crv_norm_mul_le_one__76218967bee1
-- name    : P2M_Formalism_L2_Th1_B_Crv_norm_mul_le_one__76218967bee1
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:56:47.918133+00:00
-- url     : https://prove2.me/theorems/6d5b2bca-2d27-550a-8e10-c3d109e1483b
-- title:
--   P2 M Formalism L2 Th1 B Crv norm mul le one  76218967bee1: P2 M Formalism L2 Th1 B Crv norm mul le one  76218967bee1
-- statement:
--   The P2 M Formalism L2 Th1 B Crv norm mul le one  76218967bee1 construction uses the P2 M Formalism L2 Th1 B Crv norm mul le one  76218967bee1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/FrobeniusFibreCurves/LogarithmicSubstitution/NormHalfB2SubTwoTorsionLeOne.lean#L46-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/FrobeniusFibreCurves/LogarithmicSubstitution/NormHalfB2SubTwoTorsionLeOne.lean#L46-L48

import Definitions.hex_03.hex_62.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_TwoTorsionU
import Definitions.hex_91.hex_ba.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalB
import Definitions.hex_79.hex_9b.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_SigmaOneCocycleShifted
import Definitions.hex_89.hex_40.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_MultiplicationBiadditiveHolds
import Definitions.hex_80.hex_1f.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementC
import Definitions.hex_6d.hex_77.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementW
import Definitions.hex_e2.hex_bf.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_NormHalfB2SubTwoTorsionLeOne
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_3a.hex_29.Thm_Formalism_L2_Th1_A_bridgeCurve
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
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.B Formalism.L2.Th1.B.Crv
open Formalism.DworkPowerSeriesWeights (Integral)
open Formalism.InvariantFactorPaths.G7 (Simeq at1 cob d1 swap2 DivAB)
open Formalism.L2.Th1.A (fgl iSer logSer wpReg g₂ g₃ IntModel xS bridgeWp bridgeLaw bridgeCurve)
variable {K : Type} [NormedField K] [IsUltrametricDist K]

theorem P2M_Formalism_L2_Th1_B_Crv_norm_mul_le_one__76218967bee1 {a b : K} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a * b‖ ≤ 1 := by sorry

alias «Formalism».«L2».«Th1».«B».«Crv».«norm_mul_le_one'» := P2M_Formalism_L2_Th1_B_Crv_norm_mul_le_one__76218967bee1
