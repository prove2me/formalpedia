-- Prove2me | Theorems.hex_ac.hex_cc.Thm_GlobalTheory_RSThetaCont_setIntegral_eq_zero_of_scalar
-- name    : GlobalTheory.RSThetaCont.setIntegral_eq_zero_of_scalar
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-17T23:07:12.434861+00:00
-- url     : https://prove2.me/theorems/accc77cc-03ce-5762-b31a-7f7102d413c4
-- title:
--   RSTheta Cont: set Integral eq zero of scalar
-- statement:
--   The RSTheta Cont construction uses the set Integral eq zero of scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ThetaIntegralContinuationNearRealHalfLinePoleOne.lean#L88-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ThetaIntegralContinuationNearRealHalfLinePoleOne.lean#L88-L99

import Mathlib
import Definitions.hex_3e.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOfMemSmoothSpan
import Definitions.hex_ba.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemMspan
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_05.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsNormRsHatLeConst
import Definitions.hex_ec.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaIntegralUpperMspan
import Definitions.hex_3e.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousIntegralOfCompact
import Definitions.hex_59.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SetIntegralRsHatZero
import Definitions.hex_b4.hex_45.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspFormRapidKernelSmoothSpanSmoothCuspidalBound
import Definitions.hex_05.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankinSelbergThetaIntegralPoleRapidKernelSpanStatement
import Definitions.hex_00.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankinSelbergKernelZeroCoeffTwoCentralCharsStatement
import Definitions.hex_ca.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsFundamentalDomainDetShellLatticeGLStatement
import Definitions.hex_4d.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralAbsDetCpowBoundedShellEntireStatement
import Definitions.hex_4e.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegralDetLeOneEqGeometricSeriesShellsStatement
import Definitions.hex_2a.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAnalyticSubOneDivOneSubUnitMulExpStatement
import Definitions.hex_67.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ThetaIntegralContinuationNearRealHalfLinePoleOne
import Theorems.hex_1c.hex_80.Thm_PI_CharIdemW_scalar

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology GlobalTheory.CuspRep GlobalTheory.UnitaryBC GroundTheory.Global.IdeleGroup Formalism.L2.Host
open scoped nonZeroDivisors ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.RSThetaCont
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem GlobalTheory.RSThetaCont.setIntegral_eq_zero_of_scalar (μ : Measure (GA E a)) [μ.IsHaarMeasure] {S : Set (GA E a)}
    (hS : IsFundamentalDomain (latticeGL E a) S μ) {F : GA E a → ℂ} (hinv : ∀ γ ∈ latticeGL E a, ∀ g, F (γ * g) = F g)
    (z : Neutral.B1.Ideles E) {ν : ℂ} (hν : ν ≠ 1) (hz : ∀ g, F (GeneralLinearGroup.scalar (Fin a) z * g) = ν * F g) :
    ∫ g in S, F g ∂μ = 0 := by sorry
