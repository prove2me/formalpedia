-- Prove2me | Theorems.hex_d3.hex_34.Thm_GlobalTheory_ThetaTransl_CubeSer_padicTaylorSeries_deriv_eq_derivative
-- name    : GlobalTheory.ThetaTransl.CubeSer.padicTaylorSeries_deriv_eq_derivative
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T03:08:09.9897+00:00
-- url     : https://prove2.me/theorems/d3344824-c274-58f1-84b2-fcd92d1f6ba9
-- title:
--   Cube Ser: padic Taylor Series deriv eq derivative
-- statement:
--   The Cube Ser construction uses the padic Taylor Series deriv eq derivative property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SigmaStarCubeDerivWeierstrassPParameterSeriesBou.lean#L39-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SigmaStarCubeDerivWeierstrassPParameterSeriesBou.lean#L39-L48

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_d7.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Cval
import Definitions.hex_13.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntSerOfIsWq
import Definitions.hex_a1.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SigmaStarSquareQuotientInModelParameter
import Definitions.hex_f9.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicComplexIntegralBoundedSeriesLaws
import Definitions.hex_5a.hex_36.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SqThD
import Definitions.hex_d5.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TaylorSeriesInParameterRescaleOfAlgebraic
import Definitions.hex_cf.hex_3b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_JetIntegrality_InvOmega
import Definitions.hex_ff.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SigmaStarCubeDerivWeierstrassPParameterSeriesBou
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory.EvenTheta GlobalTheory.ThetaTransl
noncomputable section
open GlobalTheory GlobalTheory.ThetaTransl GlobalTheory.ThetaTransl.CubeSer
open PowerSeries
variable {p : ℕ} [Fact p.Prime]

theorem GlobalTheory.ThetaTransl.CubeSer.padicTaylorSeries_deriv_eq_derivative (lam : Qbar →+* ℂ_[p]) {F : ℂ → ℂ} (hF : AlgEnt F) :
    GL3Theta.ser1 lam (deriv F) = derivative ℂ_[p] (GL3Theta.ser1 lam F) := by sorry
