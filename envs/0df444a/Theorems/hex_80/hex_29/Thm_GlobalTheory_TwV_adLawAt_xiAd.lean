-- Prove2me | Theorems.hex_80.hex_29.Thm_GlobalTheory_TwV_adLawAt_xiAd
-- name    : GlobalTheory.TwV.adLawAt_xiAd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T02:09:20.719721+00:00
-- url     : https://prove2.me/theorems/80293306-c43e-5a45-aa8e-b3d1d4c580ed
-- title:
--   Tw V: ad Law At xi Ad
-- statement:
--   The Tw V construction uses the ad Law At xi Ad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AdelicChainDatumCharacterLawsJointKernel.lean#L62-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AdelicChainDatumCharacterLawsJointKernel.lean#L62-L116

import Mathlib
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_ce.hex_40.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ChartPointsExistAndClassPointsRepresentativesStatement
import Definitions.hex_2a.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CouplingCosetEqChartPointCosetStatement
import Definitions.hex_67.hex_98.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StepCharacterLawsNormOneIdelesOfKernelChainStatement
import Definitions.hex_30.hex_66.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteAdelicDatumRationalInvarianceOfKernelChainStatement
import Definitions.hex_38.hex_66.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicDatumInvarianceSupportKernelChainStatement
import Definitions.hex_b4.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicFiniteDatumIntegralOffBadPrimesStatement
import Definitions.hex_a1.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDatumDependsOnlyAtBadPlacesMatrixStepStatement
import Definitions.hex_29.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDatumLevelEquivarianceAtMatrixStepsStatement
import Definitions.hex_76.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDatumDependsOnlyAtBadPlacesFirstCoupledSteStatement
import Definitions.hex_1d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicDatumLevelEquivarianceFirstCoupledStepStatement
import Definitions.hex_61.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SymmTransSymm
import Definitions.hex_61.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LastStepAdelicDatumLevelEquivarianceStatement
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_cf.hex_79.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocBases
import Definitions.hex_ff.hex_34.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicChainDatumCharacterLawsJointKernel
import Theorems.hex_59.hex_7a.Thm_Formalism_L2_Th1_B_E2_cX

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.UG Formalism.L2.Col Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat Formalism.L2.Forms Formalism.L2.Ker Formalism.MainNotions Formalism.L2.DIV Formalism.MainNotions.G GlobalTheory.TwU
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwV
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.TwV.adLawAt_xiAd : UnderTie (fun {D L hT Gi Gl Kc Y cX ex t u μ St} A dtU a => AdLawAt A dtU a (xiAd A a) (muOf t u μ dtU)) := by sorry
