-- Prove2me | Theorems.hex_91.hex_18.Thm_GlobalTheory_ColFourier_vecCoeff_zero_eq_zero
-- name    : GlobalTheory.ColFourier.vecCoeff_zero_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:34:18.055936+00:00
-- url     : https://prove2.me/theorems/91182cbc-8104-581a-af26-fdb7ffa0da3c
-- title:
--   Col Fourier: vec Coeff zero eq zero
-- statement:
--   The Col Fourier construction uses the vec Coeff zero eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntersectionFamilyMultilinear.lean#L80-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntersectionFamilyMultilinear.lean#L80-L132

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

theorem GlobalTheory.ColFourier.vecCoeff_zero_eq_zero : ∀ (E : Type) [Field E] [NumberField E] (k m : ℕ), m + 1 ≤ k → ∀ (φ : GA E (k + 1) → ℂ),
    Continuous φ → (∀ γ g, φ (ratGL E (k + 1) γ * g) = φ g) →
    (∀ r, 0 < r → r ≤ k → ∀ g, avg (ratV E (UnipotentBlockColumnIndex (k + 1) r k)) (fun x => φ (blkU x * g)) = 0) →
    ∀ g : GA E (k + 1), GroundTheory.Automorphic.FourierWhittaker.vecCoeff (fun z : Fin (m + 1) → Ad E =>
      partialCoeff φ (m + 1 + 1) (GroundTheory.Automorphic.FourierWhittaker.colGL (m + 1) z * g)) (0 : Fin (m + 1) → E) = 0 := by sorry
