-- Prove2me | Theorems.hex_b6.hex_e7.Thm_GlobalTheory_TwV_DelA_transpC_eval_aeval
-- name    : GlobalTheory.TwV.DelA.transpC_eval_aeval
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:52:07.638783+00:00
-- url     : https://prove2.me/theorems/b6e7e577-ceb7-5725-a443-e9314246f6aa
-- title:
--   Del A: transp C eval aeval
-- statement:
--   The Del A construction uses the transp C eval aeval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TransportedPolynomialComplexPointEvaluation.lean#L16-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TransportedPolynomialComplexPointEvaluation.lean#L16-L21

import Mathlib
import Definitions.hex_d7.hex_05.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RkLe
import Definitions.hex_9b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_EvalStdFramesEqDetPowerMulBlockValue
import Definitions.hex_78.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OperatorPolynomialCoeffsWeightExtendedByZeroStatement
import Definitions.hex_9a.hex_43.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FramePolynomialsWeightRealisedNextLevelStatement
import Definitions.hex_6a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ModelPartitionSizeExtensionFirstLastRowsStatement
import Definitions.hex_ed.hex_db.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SecondKernelProjection
import Definitions.hex_d3.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TransportedPolynomialComplexPointEvaluation
import Theorems.hex_aa.hex_f4.Thm_Formalism_MainNotions_Proposition5Numerics_CoefGe_aeval

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert Formalism.UG Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.KerInert.SecondKernelProjection Formalism.L2.KerInert.QuadraticBaseChangeGL3 Formalism.L2.KerInert.SecondKernelDifference Formalism.L2.KerInert.SecondKernelHermitian GlobalTheory.TwV.DelA
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.DelA
open MvPolynomial

theorem GlobalTheory.TwV.DelA.transpC_eval_aeval {σ κ : Type} (x : κ → ℂ) (g : σ → MvPolynomial κ ℂ) (Q : MvPolynomial σ ℂ) :
    eval x (aeval g Q) = eval (fun i => eval x (g i)) Q := by sorry
