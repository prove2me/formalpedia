-- Prove2me | Theorems.hex_db.hex_4b.Thm_GlobalTheory_ColFourier_hasSum_integral_mul_of_periodic
-- name    : GlobalTheory.ColFourier.hasSum_integral_mul_of_periodic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:33:57.354614+00:00
-- url     : https://prove2.me/theorems/db4be6b7-210a-5ebd-b3d4-badd7068da37
-- title:
--   Col Fourier: has Sum integral mul of periodic
-- statement:
--   The Col Fourier construction uses the has Sum integral mul of periodic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntersectionFamilyMultilinear.lean#L167-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntersectionFamilyMultilinear.lean#L167-L212

import Mathlib
import Definitions.hex_01.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadNatZero
import Definitions.hex_0f.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RsTermZero
import Definitions.hex_88.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ZintZero
import Definitions.hex_ba.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemMspan
import Definitions.hex_36.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnrOutside
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_f6.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAddHaarMeasureVolumeLie
import Definitions.hex_b7.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SchurDir
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_3d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicUnitriangularMulMemUnipotentTimesIntegral
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_65.hex_e6.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Injective
import Definitions.hex_50.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnfoldMirabolic
import Definitions.hex_09.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LintegralThetaSeriesUnfoldMirabolic
import Definitions.hex_e4.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPsiLocNeOne
import Definitions.hex_4b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MeasurePreservingToMixedPiSymm
import Definitions.hex_4a.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IteratedColumnTransformEqGlobalWhittaker
import Definitions.hex_7c.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsGenericOfIsLocComp
import Definitions.hex_d6.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsMirabolicWhittakerStageTopOfVanishingBlockAver
import Definitions.hex_e8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntersectionFamilyMultilinear
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GlobalTheory.CuspRep GlobalTheory.JSW Formalism.UG GlobalTheory.LFun Formalism.L2.Host
open scoped ENNReal ComplexConjugate ContDiff
open GlobalTheory.MirTower GlobalTheory.CuspGeneric
open GroundTheory.Automorphic.FourierWhittaker (partialCoeff blockGL uGL)
noncomputable section
open GlobalTheory GlobalTheory.ColFourier
open Matrix GroundTheory.Automorphic GroundTheory.Automorphic.FourierWhittaker GroundTheory.Automorphic.GJMatrix GroundTheory.Global
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.ColFourier.hasSum_integral_mul_of_periodic : ∀ (E : Type) [Field E] [NumberField E] (n : ℕ) (G f : (Fin n → Ad E) → ℂ) (c : (Fin n → E) → ℂ),
    Continuous G → Integrable G (GroundTheory.Automorphic.GJMatrix.adeleMeasurePi E) → Continuous f → (∃ C : ℝ, ∀ x, ‖f x‖ ≤ C) →
    (∀ (η : Fin n → E) x, f ((fun i => algebraMap E (Ad E) (η i)) + x) = f x) → (Summable fun ξ => ‖c ξ‖) →
    (∀ x, ∑' η : Fin n → E, G ((fun i => algebraMap E (Ad E) (η i)) + x) =
      ∑' ξ : Fin n → E, c ξ * (GroundTheory.Global.adelicChar E (-GroundTheory.Automorphic.FourierWhittaker.pair ξ x) : ℂ)) →
    HasSum (fun ξ : Fin n → E => c ξ * GroundTheory.Automorphic.FourierWhittaker.vecCoeff f ξ)
      (∫ x, G x * f x ∂GroundTheory.Automorphic.GJMatrix.adeleMeasurePi E) := by sorry
