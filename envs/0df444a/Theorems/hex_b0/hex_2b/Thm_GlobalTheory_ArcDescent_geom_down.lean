-- Prove2me | Theorems.hex_b0.hex_2b.Thm_GlobalTheory_ArcDescent_geom_down
-- name    : GlobalTheory.ArcDescent.geom_down
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T20:22:04.148312+00:00
-- url     : https://prove2.me/theorems/b02b5737-3627-55eb-882c-53f00069df8b
-- title:
--   Arc Descent: geom down
-- statement:
--   The Arc Descent construction uses the geom down property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ArcDataDescendsPrincipalIdealSubring.lean#L251-L301
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ArcDataDescendsPrincipalIdealSubring.lean#L251-L301

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_6d.hex_41.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsPullQk
import Definitions.hex_5f.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsTauCanonicalIffOfIsPullDegTauBimult
import Definitions.hex_5f.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PsiUnitOnNearOfTauCan
import Definitions.hex_2f.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsCountableModel
import Definitions.hex_a3.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PsiEvenTauBimultDescendOfInjective
import Definitions.hex_6e.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PsiRelationDescendsFieldExtension
import Definitions.hex_5c.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsArcLiftExtensionLargerClosedField
import Definitions.hex_2b.hex_03.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SeesawRigidifiedLineBundleDenseFibres
import Definitions.hex_d6.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_InjectiveOfIsAlgebraic
import Definitions.hex_54.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ArcDataDescendsPrincipalIdealSubring
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcDescent
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ArcPull GlobalTheory.TorusExt GlobalTheory.PsiRelationDescent
open GlobalTheory.PsiEvenPull (proj)
open scoped CategoryTheory.Obj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Geo.Tor.Level H} {c : Coeff l}
  {O : Type} [CommRing O] {β : O →+* c.F} {R K : Type} [CommRing R] [IsDomain R] [CharZero R] [Field K] {f : R →+* K}
  {b : O →+* R}
open Classical

theorem GlobalTheory.ArcDescent.geom_down (hL : Laws) (hφ : Function.Injective f) (a' : ArcIn Dw l β K (f.comp b)) {D₀ : DegPre R}
    (p : IsPullDeg f D₀ a'.D₀) [Module (𝓞 E) D₀.X] (oa : letI := H.starRing; D₀.OAct (𝓞 E)) (hB : D₀.TauBimult)
    (hx : ∀ (a : 𝓞 E) y, p.xe (a • y) = a • p.xe y)
    (ho : letI := H.starRing; ∀ a, (a'.oa.onB.act a).left ≫ proj p = proj p ≫ (oa.onB.act a).left)
    (eta : Dw.La → QkPt D₀ (FractionRing R) l.M) (etaA : Dw.La → QkPt D₀ (FractionRing R) l.A)
    (h₁ : ∀ v, IsPullQk p (eta v) (a'.eta v)) (h₂ : ∀ v, IsPullQk p (etaA v) (a'.etaA v))
    (F : Type) [Field F] [IsAlgClosed F] [Algebra (FractionRing R) F] (r z : O)
    (hr : ((β r : c.F) : ℂ) = H.rt0) (hz : ((β z : c.F) : ℂ) = zeta l.A) (f₀ : R →+* F)
    (hf₀ : f₀ = (algebraMap (FractionRing R) F).comp (algebraMap R _)) : letI := H.starRing
    (∀ τ : 𝓞 E →+* F, ∃ n, LieMult (ofRingAct oa.onB.toRingAct) (spMap f₀) τ n ∧
      n + Module.finrank (𝓞 E) D₀.X = if τ H.rt = f₀ (b r) then Dw.p else Dw.q) ∧
    ∃ I : TateIsoQ Dw D₀ oa F, (I.ζ l.A : F) = f₀ (b z) ∧
      (∀ a q, QkExt (algebraMap _ F) (etaA a) q → QkPt.Equiv D₀ F q (I.ev l.A a)) ∧
      ∀ a ∈ l.Mb.map (H.bar : 𝓞 E →+* 𝓞 E) • (⊤ : Submodule (𝓞 E) Dw.La), ∀ q,
        QkExt (algebraMap _ F) (eta a) q → QkPt.Equiv D₀ F q (I.ev l.M a) := by sorry
