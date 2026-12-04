-- Prove2me | Theorems.hex_db.hex_1c.Thm_GlobalTheory_MomN_rankOne_base_weight_eq_cmTheta
-- name    : GlobalTheory.MomN.rankOne_base_weight_eq_cmTheta
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T14:19:16.47621+00:00
-- url     : https://prove2.me/theorems/db1cd97f-2d31-5edf-bb71-ff6ca2cce317
-- title:
--   Mom N: rank One base weight eq cm Theta
-- statement:
--   The Mom N construction uses the rank One base weight eq cm Theta property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/CmThetaTranslatesPrimeToQIntegral.lean#L42-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/CmThetaTranslatesPrimeToQIntegral.lean#L42-L43

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_1b.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_StatementB
import Definitions.hex_12.hex_e0.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PStdChar
import Definitions.hex_f3.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SpanRangeEmb4EqTop
import Definitions.hex_2d.hex_48.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LatticeJetsAreBoundedMomentsPullbackStatement
import Definitions.hex_a1.hex_39.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CmBaseFieldIntegersAndCurveIdealFactsStatement
import Definitions.hex_7f.hex_62.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DiscOneScaleRatioIdealRingAlgebraicUnitStatement
import Definitions.hex_e0.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EvenThetaFunctionCmLatticeIntegralSplitPrimeStatement
import Definitions.hex_3a.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslatePrimeToOrderPreservesThetaIntegralityStatement
import Definitions.hex_55.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EvenThetaIteratedDerivZeroAlgebraicStatement
import Definitions.hex_2c.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CmThetaTranslatesPrimeToQIntegral
import Theorems.hex_89.hex_e4.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_Test_herm
import Theorems.hex_12.hex_56.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_G0_herm
import Theorems.hex_15.hex_55.Thm_GlobalTheory_MomOne_OrthFrame_rankOne_base_weight_eq_cmTheta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.MomN
open Formalism.L2.Th1.F (herm altE cmTheta)
open scoped ComplexConjugate ComplexOrder
open GlobalTheory GlobalTheory.MomN

theorem GlobalTheory.MomN.rankOne_base_weight_eq_cmTheta (d : ℕ) : JMB.w0 d = cmTheta 1 d := by sorry
