-- Prove2me | Theorems.hex_d1.hex_e1.Thm_P2M_GlobalTheory_ThetaZeroAlg_g__g__mem_Qbar_63af60997f46
-- name    : P2M_GlobalTheory_ThetaZeroAlg_g__g__mem_Qbar_63af60997f46
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T13:36:34.432744+00:00
-- url     : https://prove2.me/theorems/d1e13d8a-cd4e-5c51-8f8f-ab71edec6c16
-- title:
--   P2 M Global Theory Theta Zero Alg g  g  mem Qbar 63af60997f46: P2 M Global Theory Theta Zero Alg g  g  mem Qbar 63af60997f46
-- statement:
--   The P2 M Global Theory Theta Zero Alg g  g  mem Qbar 63af60997f46 construction uses the P2 M Global Theory Theta Zero Alg g  g  mem Qbar 63af60997f46 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/EvenThetaIteratedDerivZeroAlgebraic.lean#L42-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/EvenThetaIteratedDerivZeroAlgebraic.lean#L42-L58

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_83.hex_f9.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FourthTensorThetaEqKernel
import Definitions.hex_57.hex_8e.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_EisensteinRecursion
import Definitions.hex_74.hex_fe.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PStdOK
import Definitions.hex_a0.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_PeriodRelations_ConjCls
import Definitions.hex_a2.hex_1f.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_WeierstrassUniqueness_ExistsPeriodPairOfIsLat
import Definitions.hex_ad.hex_45.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GaloisTorsionConjugacy_TorsValsFinite
import Definitions.hex_c2.hex_44.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JInvNormLeOne
import Definitions.hex_28.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_AlgebraicIsogenyConstantOfIsogenyFormula
import Definitions.hex_cb.hex_12.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EvenThetaIteratedDerivZeroAlgebraic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThetaZeroAlg
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions Formalism.L2.Ker
open GlobalTheory.IsogConst
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}

theorem P2M_GlobalTheory_ThetaZeroAlg_g__g__mem_Qbar_63af60997f46 (B : Base D cc δ) (hcc : TaylorLogMetric.IsCurveIdeal D cc) (hδ : TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ) :
    B.L.g₂ ∈ TaylorLogMetric.Qbar ∧ B.L.g₃ ∈ TaylorLogMetric.Qbar := by sorry

alias «GlobalTheory».«ThetaZeroAlg».«g₂_g₃_mem_Qbar» := P2M_GlobalTheory_ThetaZeroAlg_g__g__mem_Qbar_63af60997f46
