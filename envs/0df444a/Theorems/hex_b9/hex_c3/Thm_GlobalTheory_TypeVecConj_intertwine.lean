-- Prove2me | Theorems.hex_b9.hex_c3.Thm_GlobalTheory_TypeVecConj_intertwine
-- name    : GlobalTheory.TypeVecConj.intertwine
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T09:10:04.669318+00:00
-- url     : https://prove2.me/theorems/b9c3f2ab-d044-5bc7-afd8-02e6a068b0bf
-- title:
--   Type Vec Conj: intertwine
-- statement:
--   The Type Vec Conj construction uses the intertwine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TypePrimeFiniteGroupInductionFactor.lean#L117-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TypePrimeFiniteGroupInductionFactor.lean#L117-L151

import Mathlib
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_73.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsComp
import Definitions.hex_f1.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLiftAt
import Definitions.hex_fe.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsotInDetectByEqvMap
import Definitions.hex_86.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteTypeVectorDetectedLocalComponentEquivarianStatement
import Definitions.hex_a8.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTrivOutsideLoc
import Definitions.hex_6d.hex_11.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReductionGLSurjective
import Definitions.hex_6a.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TrivOutsideMul
import Definitions.hex_95.hex_60.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlacesInjective
import Definitions.hex_ac.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RowsAtLevelsFixedPrincipalCongruenceTypePlacesStatement
import Definitions.hex_73.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GoodProjectorEqGoodIdempotentTypePlacesStatement
import Definitions.hex_c9.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitCompletionSymmContinuous
import Definitions.hex_ea.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CenLocOfCenReal
import Definitions.hex_5e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoreEq
import Definitions.hex_86.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoFormsOff
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsRhoPtOfSplitting
import Definitions.hex_73.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsComp
import Definitions.hex_4a.hex_8c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroWild_bcd00ddcccd6dbbf
import Definitions.hex_37.hex_38.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroSupport_dfb73a3cc2ec71f1
import Definitions.hex_9d.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalGlobalAboveL
import Definitions.hex_09.hex_23.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TypePrimeFiniteGroupInductionFactor
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.Aut Formalism.AUTREP Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2 Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev GlobalTheory.TypeRec GlobalTheory.TypeVec
attribute [local instance] GlobalTheory.TypeRec.factG Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.TypeVecConj

theorem GlobalTheory.TypeVecConj.intertwine {D : D7} {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    {SA : Submodule ℂ A} {SB : Submodule ℂ B} (ρA : Representation ℂ (G0g D.nd) SA) (ρB : Representation ℂ (G0g D.nd) SB)
    (N : Submodule ℂ A) (q : A →ₗ[ℂ] B)
    (hstep : ∀ (k : Fin 2) (v : D.nd.PlG k) (m : GL (Fin D.R.r) (ZMod (D.host.g k))) (z : SA), (z : A) ∈ N →
      ((ρA (GlobalTheory.GoodTypes.facHom D k v m) z : SA) : A) ∈ N ∧ ∀ z' : SB, (z' : B) = q z →
        ((ρB (GlobalTheory.GoodTypes.facHom D k v m) z' : SB) : B) = q (ρA (GlobalTheory.GoodTypes.facHom D k v m) z)) :
    ∀ (a : MonoidAlgebra ℂ (G0g D.nd)) (z : SA) (z' : SB), (z : A) ∈ N → (z' : B) = q z →
      ((ρA.asAlgebraHom a z : SA) : A) ∈ N ∧ ((ρB.asAlgebraHom a z' : SB) : B) = q (ρA.asAlgebraHom a z) := by sorry
