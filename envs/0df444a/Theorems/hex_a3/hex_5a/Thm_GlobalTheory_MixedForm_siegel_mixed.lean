-- Prove2me | Theorems.hex_a3.hex_5a.Thm_GlobalTheory_MixedForm_siegel_mixed
-- name    : GlobalTheory.MixedForm.siegel_mixed
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:28:21.253337+00:00
-- url     : https://prove2.me/theorems/a35abd90-842c-5b71-a427-341def045f21
-- title:
--   Mixed Form: siegel mixed
-- statement:
--   The Mixed Form construction uses the siegel mixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearWeilFunctionalLocalUniqueness.lean#L209-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearWeilFunctionalLocalUniqueness.lean#L209-L246

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_ea.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagonalLagrangianInvariantForm
import Definitions.hex_09.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicHeisenbergActsByLocalSchrodinger
import Definitions.hex_53.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzRestrictFinitePlaceMemSchwartzBruh
import Definitions.hex_38.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzSpaceTranslateMemOfMem
import Definitions.hex_c0.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensFormBox
import Definitions.hex_6e.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedProjectionPreservesSchwartzAdmStatement
import Definitions.hex_8e.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatPartialEvaluationStatement
import Definitions.hex_01.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoxProductDiagonalFunctionalNeZeroStatement
import Definitions.hex_b1.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTranslationInvariantFunctionalStatement
import Definitions.hex_50.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCharacterNormOneUnitStatement
import Definitions.hex_cd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DistribHaarCharSupportedIdeleEqLocalAbsValueStatement
import Definitions.hex_9a.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalNormUnramifiedFactorizationStatement
import Definitions.hex_be.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExistsStatement
import Definitions.hex_c9.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPairOfIsTriple
import Definitions.hex_0f.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalGLEmbeddingUnitary
import Definitions.hex_ac.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerPreservesSchwartzBruhat
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdCharNegOneOfStandardTraceAdelicAddChar
import Definitions.hex_32.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearWeilFunctionalLocalUniqueness
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_8d.hex_09.Thm_PI_VolStabS_IsAdmS_adm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.LatVac
open scoped Matrix GlobalTheory.VacAny
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.MixedForm
variable {R : Type} [CommRing R] [Invertible (2 : R)] {E : Type} [CommRing E] [Algebra R E] {c : E →ₐ[R] E}
  {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

theorem GlobalTheory.MixedForm.siegel_mixed {C : TestClass R} {ψ : AddChar R ℂ} {ξ : E} {JA : Matrix α α E} {JB : Matrix β β E} {κ : Type} [Fintype κ]
    {d : Darboux (symp c ξ JA JB) κ} {χ : Eˣ →* Circle} {om : UG c JB →* Module.End ℂ ((κ → R) → ℂ)}
    (h : IsWeilB c C ψ ξ JA JB d χ om) (ε : E) (h1 : ε * ε = ε) (h2 : ε * c ε = 0) (h3 : c (c ε) = ε)
    (l : ((κ ⊕ κ → R) → ℂ) →ₗ[ℂ] ℂ) (hl : l ∈ C.adm (κ ⊕ κ))
    (hinv : ∀ z : Matrix α β E, ∀ Φ ∈ C.sp (κ ⊕ κ), l (schr ψ (Sum.elim (d.e ((1 - ε) • z)).1 (d.e ((1 - c ε) • z)).1,
      Sum.elim (d.e ((1 - ε) • z)).2 (-(d.e ((1 - c ε) • z)).2)) Φ) = l Φ)
    (g : UG c JB) (hg : (1 - ε - c ε) • (((g : GL β E) : Matrix β β E) - 1) = 0) (t : GL β E)
    (ht : (t : Matrix β β E) = 1 + c ε • (((g : GL β E) : Matrix β β E) - 1))
    (φ₁ φ₂ : (κ → R) → ℂ) (hφ₁ : φ₁ ∈ C.sp κ) (hφ₂ : φ₂ ∈ C.sp κ) (hb : boxFun φ₁ φ₂ ∈ C.sp (κ ⊕ κ)) :
    l (boxFun (om g φ₁) φ₂) = (χ (Matrix.GeneralLinearGroup.det t) : ℂ) *
        (((C.modu (Units.map (Algebra.norm R : E →* R) (Matrix.GeneralLinearGroup.det t)) : ℝ) ^
          ((Fintype.card α : ℝ) / 2) : ℝ) : ℂ) * l (boxFun φ₁ φ₂) := by sorry
