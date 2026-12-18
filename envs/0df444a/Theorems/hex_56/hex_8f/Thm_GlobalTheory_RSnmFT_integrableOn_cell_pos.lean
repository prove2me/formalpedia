-- Prove2me | Theorems.hex_56.hex_8f.Thm_GlobalTheory_RSnmFT_integrableOn_cell_pos
-- name    : GlobalTheory.RSnmFT.integrableOn_cell_pos
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-17T21:54:43.389483+00:00
-- url     : https://prove2.me/theorems/568f87c1-a29e-5623-83d0-4a8f15c99bee
-- title:
--   RSnm FT: integrable On cell pos
-- statement:
--   The RSnm FT construction uses the integrable On cell pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RankinSelbergCellIntegralFinitePartNonneg.lean#L154-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RankinSelbergCellIntegralFinitePartNonneg.lean#L154-L173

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
import Definitions.hex_56.hex_db.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CellLintegral
import Definitions.hex_3e.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOfMemSmoothSpan
import Definitions.hex_7b.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LintegralUnipotentCellPosLtTopContinuous
import Definitions.hex_bf.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NAInterSupSSubset
import Definitions.hex_b4.hex_45.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CuspFormRapidKernelSmoothSpanSmoothCuspidalBound
import Definitions.hex_d1.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivariantProj
import Definitions.hex_62.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WhitMulLocGLDiagPowOfFixed
import Definitions.hex_95.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousGlobalWhittakerCoefficientGLAdeles
import Definitions.hex_23.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinsuppVanishingOnEquivComplProd
import Definitions.hex_27.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsOpenAdelicUnipotentTimesIntegralOutsideSet
import Definitions.hex_65.hex_e6.Def_GroundTheory_AutomorphicForms_MultiplicityOne_Injective
import Definitions.hex_67.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SuperDiagBlockGL
import Definitions.hex_ef.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMulSupSFinGL
import Definitions.hex_aa.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LintegralRankinSelbergThetaEqWhittakerUnfolding
import Definitions.hex_d6.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsMirabolicWhittakerStageTopOfVanishingBlockAver
import Definitions.hex_55.hex_30.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LintegralThetaAboveDetOne
import Definitions.hex_04.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LintegralThetaBelowDetOne
import Definitions.hex_ed.hex_85.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankinSelbergCellIntegralFinitePartNonneg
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
noncomputable section
open GlobalTheory GlobalTheory.RSnmFT
open GroundTheory.Automorphic.FourierWhittaker
open scoped Pointwise

theorem GlobalTheory.RSnmFT.integrableOn_cell_pos {E : Type} [Field E] [NumberField E] {n : ℕ} (μ : Measure (GA E n)) [μ.IsHaarMeasure]
    (S : Finset (HeightOneSpectrum (𝓞 E))) {𝓕 : Set (GA E n)} (h𝓕 : IsFundamentalDomain (GlobalTheory.CellDec.NE E n) 𝓕 μ)
    {B : GA E n → ℝ} (hc : Continuous B) (hB0 : ∀ g, 0 ≤ B g)
    (hN : ∀ u ∈ GlobalTheory.CellDec.NA E n, ∀ g, B (u * g) = B g) {K : Set (GA E n)} (hK : IsCompact K)
    (hs : ∀ g ∈ GlobalTheory.CellDec.C0 E n S, B g ≠ 0 → ∃ u ∈ GlobalTheory.CellDec.NA E n, u * g ∈ K)
    (h1 : ∃ g ∈ GlobalTheory.CellDec.C0 E n S, B g ≠ 0) :
    IntegrableOn B (𝓕 ∩ GlobalTheory.CellDec.C0 E n S) μ ∧ 0 < ∫ g in 𝓕 ∩ GlobalTheory.CellDec.C0 E n S, B g ∂μ := by sorry
