-- Prove2me | Theorems.hex_be.hex_be.Thm_GlobalTheory_BotMatch_local_pair
-- name    : GlobalTheory.BotMatch.local_pair
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:46:51.824224+00:00
-- url     : https://prove2.me/theorems/bebe763e-e40d-54b3-9e5f-208ff7553ebf
-- title:
--   Bot Match: local pair
-- statement:
--   The Bot Match construction uses the local pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/BotLocal.lean#L25-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/BotLocal.lean#L25-L82

import Mathlib
import Definitions.hex_2b.hex_a2.Def_Development_AutomorphicArithmetic_LocalEmbeddings_BotCoord
import Definitions.hex_c3.hex_dd.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsMaxCompactEqFrameGramSplitBasis
import Definitions.hex_4d.hex_ce.Def_Development_AutomorphicArithmetic_DivisorFrames_LocalCharConductorLeOfHeckeExponent
import Definitions.hex_69.hex_c2.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsScaledStandardPairSectionsOfMaxCompactTran
import Definitions.hex_89.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawCharacterConductorAtRamifiedPlaceStatement
import Definitions.hex_69.hex_7b.Def_Development_AutomorphicArithmetic_LocalEmbeddings_BotLocal
import Theorems.hex_38.hex_0c.Thm_Formalism_HC_Der_cm
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_a7.hex_85.Thm_GlobalTheory_GaugeEx_HermMod_Scales_comp
import Theorems.hex_7a.hex_5a.Thm_GlobalTheory_GaugeEx_HermMod_Scales_id
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_f9.hex_ed.Thm_GlobalTheory_Orb_IsGroupCoord_comp
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_8c.hex_dc.Thm_GlobalTheory_Published_SvN_Splits_comp
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix ValuativeRel
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels ComplexConjugate
open GlobalTheory.FunObj GlobalTheory.StdFrames GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.LFun.SplitTie
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels (Base Spc Model Chars Rep Acts SInf At piW chrW)
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
attribute [local instance] GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.measFv GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.borelFv
open GlobalTheory GlobalTheory.BotMatch
variable {D : D7}
set_option maxHeartbeats 1600000

theorem GlobalTheory.BotMatch.local_pair {ψ : AddChar (AF D.host.F) ℂ} {W W₁ X : HSp D} {A : GlobalTheory.ChainFr.Fr W} {A₁ : GlobalTheory.ChainFr.Fr W₁}
    {B : GlobalTheory.ChainFr.Fr X} {α β : (AE D)ˣ →* Circle} {e : Fin (W.rank + W₁.rank) ≃ Fin X.rank} {Bs : Base D.host.F D.host.E}
    {Γ : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Geo D.sp.cm.sig W.rank W₁.rank} {Xc : Chars D.host.F D.host.E} {om : Rep D.sp.cm.sig Γ.V Γ.W}
    {om' : Rep D.sp.cm.sig Γ.V' Γ.W} (h : GlobalTheory.TripleRead.IsReading ψ A A₁ B α β e Bs Γ Xc) {R Rf}
    (hM : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.IsMatched Bs Γ Xc om om' R Rf) {ΛW : Submodule (𝓞 D.host.E) (Fin W.rank → D.host.E)}
    (sW : IsSelfDualC (GlobalTheory.Grid.sgn true W) ΛW) {βW : GL (Fin W.rank) (Lev.EAf D)} (fW : Formalism.L2.DIV.IsFrame βW ΛW)
    (hL : Γ.V.L = GlobalTheory.TripleSpaceW.conjSub ΛW) (βW₁ : GL (Fin W₁.rank) (Lev.EAf D)) (βX : GL (Fin X.rank) (Lev.EAf D))
    {νH : Formalism.L2.Host.HChar D.host.E} (hν : ChrEq (α / β) νH) (i : Bs.P) (hi : i.1 ∈ Xc.T) {c : ℕ}
    (hc : GlobalTheory.CMVal.ExpAt νH (splitPrime (Bs.τ i)) c) :
    ∃ (I : ((Fin W.rank × Fin (W.rank + W₁.rank) → Fv D.host.F i.1) → ℂ) →ₗ[ℂ]
        (Matrix (Fin W.rank) (Fin (W.rank + W₁.rank)) (Fv D.host.F i.1) → ℂ))
      (I' : ((Fin W₁.rank × Fin (W.rank + W₁.rank) → Fv D.host.F i.1) → ℂ) →ₗ[ℂ]
        (Matrix (Fin W₁.rank) (Fin (W.rank + W₁.rank)) (Fv D.host.F i.1) → ℂ))
      (φ : (Fin W.rank × Fin (W.rank + W₁.rank) → Fv D.host.F i.1) → ℂ)
      (φ' : (Fin W₁.rank × Fin (W.rank + W₁.rank) → Fv D.host.F i.1) → ℂ) (lam : ℂ),
      Γ.M.IsLinW Bs.ψ (Bs.τ i) (Γ.V.bas i) (Γ.W.bas i) I ∧ Γ.M'.IsLinBar Bs.ψ (Bs.τ i) (Γ.V'.bas i) (Γ.W.bas i) I' ∧
      φ ∈ GlobalTheory.WeilM.SB _ ∧ φ' ∈ GlobalTheory.WeilM.SB _ ∧ φ ≠ 0 ∧ φ' ≠ 0 ∧ lam ≠ 0 ∧ Rf.p i φ = Rf.p' i φ' ∧
      (∀ x : WO W X, I φ (((Γ.V.bas i)⁻¹).1 * (GlobalTheory.TripleRead.ptO (GlobalTheory.Grid.sgn true W).gram e x).map (piW (Bs.τ i)) *
          ((Γ.W.bas i)⁻¹).1ᵀ) =
        GlobalTheory.StdPairCone.stdA (chrW (α / β) (Bs.τ i)) (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.unifAt i.1) c W.rank W₁.rank
          ((((frMapO W X βW βX x).map (evW (Bs.τ i)))ᵀ).submatrix id e)) ∧
      ∀ y : WO W₁ X, I' φ' (-((Γ.V'.bas i).1ᵀ * Γ.V'.J.map (Bs.τ i) *
          (GlobalTheory.TripleRead.ptO W₁.gram e y).map (piW ((Bs.τ i).comp D.sp.cm.sig)) * (Γ.W.J.map (Bs.τ i))ᵀ * (Γ.W.bas i).1)) =
        lam * GlobalTheory.StdPairCone.stdB (chrW (α / β) (Bs.τ i)) (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.unifAt i.1) c W.rank W₁.rank
          (((GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle.dualCoord W₁ X βW₁ βX y).map (evW (Bs.τ i))).submatrix id e) := by sorry
