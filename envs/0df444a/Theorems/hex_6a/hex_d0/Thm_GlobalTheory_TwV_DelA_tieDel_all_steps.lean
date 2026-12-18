-- Prove2me | Theorems.hex_6a.hex_d0.Thm_GlobalTheory_TwV_DelA_tieDel_all_steps
-- name    : GlobalTheory.TwV.DelA.tieDel_all_steps
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T11:26:34.900465+00:00
-- url     : https://prove2.me/theorems/6ad09bdf-165e-55d6-8365-fd0edd7a4915
-- title:
--   Del A: tie Del all steps
-- statement:
--   The Del A construction uses the tie Del all steps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelSiteFrameValuesAllStepsLtM.lean#L23-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelSiteFrameValuesAllStepsLtM.lean#L23-L94

import Mathlib
import Definitions.hex_92.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RealAt
import Definitions.hex_d7.hex_05.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RkLe
import Definitions.hex_49.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EquivFrameBTheta
import Definitions.hex_65.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OperatorOnFrameAndClassSummandPolynomialStatement
import Definitions.hex_60.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OperatorPolynomialCoeffsWeightExtendedByZero
import Definitions.hex_ab.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeTupleReadingEqOfRealisingPolynomialStatement
import Definitions.hex_f3.hex_03.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnitMulSourceScalarEqNextLevelScalarStatement
import Definitions.hex_1b.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MovedFormsOperatorDegreesAtKernelSourceStatement
import Definitions.hex_c7.hex_45.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TransportedFramePolynomialComplexValuesAtPointStatement
import Definitions.hex_78.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StepDeterminantConstantUnitIndependentStatement
import Definitions.hex_21.hex_51.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsAdelicLatticeTupleDecompositionStatement
import Definitions.hex_09.hex_96.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelSiteContractionIdentityOperatorHalfStatement
import Definitions.hex_b3.hex_94.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SiteFramesAndChangedFramesInvertible
import Definitions.hex_8a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SiteSystemRanksEqDatumRanks
import Definitions.hex_4c.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelSiteFrameValuesAllStepsLtM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert Formalism.UG Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.KerInert.SecondKernelProjection Formalism.L2.KerInert.QuadraticBaseChangeGL3 Formalism.L2.KerInert.SecondKernelDifference Formalism.L2.KerInert.SecondKernelHermitian Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.KerInert.SecondKernelInstances Formalism.L2.KerInert.SecondKernelSeries GlobalTheory.TwV GlobalTheory.TwV.DelB GlobalTheory.TwV.DelA
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.DelA

theorem GlobalTheory.TwV.DelA.tieDel_all_steps : AllSites (fun {D L hT Gi Gl Kc Dx cX ex u μ w hg Lv I H X} [Fact (D.what₂.places.resChar w).Prime] {std t J} S => J.Dict std → S.Pair → S.Pos → S.Law → ∀ j < D.R.m, S.Del j) := by sorry
