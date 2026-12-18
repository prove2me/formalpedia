-- Prove2me | Theorems.hex_89.hex_92.Thm_GlobalTheory_TwV_DelA_half_rank_cast
-- name    : GlobalTheory.TwV.DelA.half_rank_cast
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-17T23:48:58.144076+00:00
-- url     : https://prove2.me/theorems/8992e1c9-3777-57aa-8d4a-d4c3e65cbe7b
-- title:
--   Del A: half rank cast
-- statement:
--   The Del A construction uses the half rank cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TargetStepScalarEq.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TargetStepScalarEq.lean#L13-L18

import Mathlib
import Definitions.hex_92.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RealAt
import Definitions.hex_d7.hex_05.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RkLe
import Definitions.hex_49.hex_50.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EquivFrameBTheta
import Definitions.hex_d0.hex_27.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelSiteModelStageWeightsEqChainWeightsStatement
import Definitions.hex_2d.hex_47.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DetRationalUnitaryOrthonormalChangeMatricesStatement
import Definitions.hex_fd.hex_57.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StepCharacterDetRationalIsometryStatement
import Definitions.hex_0d.hex_53.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TargetStepScalarEq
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

theorem GlobalTheory.TwV.DelA.half_rank_cast (R : Ranks) (j : ℕ) : (((R.N j / 2 : ℕ) : ℤ) : ℚ) = (R.N j : ℚ) / 2 := by sorry
