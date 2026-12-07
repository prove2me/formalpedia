-- Prove2me | Theorems.hex_71.hex_04.Thm_P2M_PositivityTheory_UdReth2_exists_parts__47fcdea28a60
-- name    : P2M_PositivityTheory_UdReth2_exists_parts__47fcdea28a60
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T14:57:01.379481+00:00
-- url     : https://prove2.me/theorems/71045b61-0ac6-51ed-b57f-4db3d90a643e
-- title:
--   P2 M Positivity Theory Ud Reth2 exists parts  47fcdea28a60: P2 M Positivity Theory Ud Reth2 exists parts  47fcdea28a60
-- statement:
--   The P2 M Positivity Theory Ud Reth2 exists parts  47fcdea28a60 construction uses the P2 M Positivity Theory Ud Reth2 exists parts  47fcdea28a60 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitaryDualGL/TemperedEigenvalueNorms/UnitaryDualOfHyp.lean#L48-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitaryDualGL/TemperedEigenvalueNorms/UnitaryDualOfHyp.lean#L48-L108

import Mathlib
import Definitions.hex_12.hex_74.Def_Formalism_SharpRestriction_LevelLetterCocycles_SphericalInertData
import Definitions.hex_1e.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitAtOfIsSplitPl
import Definitions.hex_87.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BaseChangeDefiniteOfCmDatumRecLaws
import Definitions.hex_76.hex_1f.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitaryDualGL_RecurrenceBaseChange_UnitaryDualOfHyp
import Definitions.hex_58.hex_2c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitaryDualGL_TemperedEigenvalueNorms_RecSpehPRecT
import Definitions.hex_de.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmGaloisRepresentationCrystalline
import Definitions.hex_1a.hex_ed.Def_GroundTheory_PAdicHodge_AInfGalois
import Definitions.hex_ee.hex_f3.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitaryDualGL_TemperedEigenvalueNorms_UnitaryDualOfHyp
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_28.hex_19.Thm_P2M_PositivityTheory_UdReth_exists_parts__4bf3d814f9a0
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host GlobalTheory.HeightCounting NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.FormDict GlobalTheory.DefiniteBC
noncomputable section
open PositivityTheory PositivityTheory.UdReth2
attribute [local instance] GlobalTheory.CuspRep.host_isCMField
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

theorem P2M_PositivityTheory_UdReth2_exists_parts__47fcdea28a60 {R : Ranks} {H : Host R} {what₂ : Rows.Data R} {N : NData R H what₂} {A : NAut N}
    {rc : RecMap A} (hNT : GlobalTheory.Published.BaseChangeDefiniteUnitary)
    (hB : GlobalTheory.Published.BernsteinUnitaryProductIrreducible) (hMW : DiscreteSpectrum H.E) (hT : TempCsdP H.E)
    (hP : RecProd rc) (hS : RecSpehP rc) (hSat : RecSatake rc) (hC : CuspRead rc)
    {n : ℕ} (hn : 1 ≤ n) {U : Submodule ℂ (UA H.E n → ℂ)} (hU : IsAutRepU U)
    (hw : ∀ τ : H.E →+* ℂ, ∃ lam, HasWeightAt U τ lam) :
    ∃ Pa : List (Part A.CG), (∀ p ∈ Pa, 1 ≤ p.a ∧ 1 ≤ p.d ∧ A.csd p.π) ∧ rankIso N A Pa = n ∧
      (∀ w, IsSplitPl H w → ∃ σ : LocIrr w n,
        IsCompAlong U (locU n w) ((cLoc w).comp (locU n w).subtype) σ.ρ ∧ isoLoc N A Pa w = rc w n σ) ∧
      (∀ w α, IsSatAt U w α → A.unr (isoLoc N A Pa w) ∧
        A.frobEig (isoLoc N A Pa w) = ubc n (Finset.univ.val.map fun i => (α i : ℂ))) ∧
      ∀ τ lam, HasWeightAt U τ lam → Pa.Nodup ∧ isoInf N A Pa τ = infOfWeight lam ∧
        isoInf N A Pa (ComplexEmbedding.conjugate τ) = (infOfWeight lam).map (fun z => -z) := by sorry

alias «PositivityTheory».«UdReth2».«exists_parts'» := P2M_PositivityTheory_UdReth2_exists_parts__47fcdea28a60
