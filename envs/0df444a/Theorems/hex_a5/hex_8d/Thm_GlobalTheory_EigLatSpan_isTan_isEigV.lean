-- Prove2me | Theorems.hex_a5.hex_8d.Thm_GlobalTheory_EigLatSpan_isTan_isEigV
-- name    : GlobalTheory.EigLatSpan.isTan_isEigV
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:56:37.642578+00:00
-- url     : https://prove2.me/theorems/a58daf0f-f7fc-5609-8643-adfaf79e02ad
-- title:
--   Eig Lat Span: is Tan is Eig V
-- statement:
--   The Eig Lat Span construction uses the is Tan is Eig V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompletedEigenLatticeLeSpanIntegralFrame.lean#L113-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompletedEigenLatticeLeSpanIntegralFrame.lean#L113-L168

import Mathlib
import Definitions.hex_48.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameCoord
import Definitions.hex_6f.hex_59.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_IntegralOf
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieLetterIntegralInIntegralEigenbasis
import Definitions.hex_40.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedEigenLatticeLeSpanIntegralFrame
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_92.hex_44.Thm_GlobalTheory_CompHt_PointOver_act
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_10.hex_94.Thm_GlobalTheory_HTLat_OmegaRank_Corr_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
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
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.FlatCore GlobalTheory.Frames
open Limits MonObj
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.EigLatSpan
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}

theorem GlobalTheory.EigLatSpan.isTan_isEigV {l : Level H} (c : Coeff l) {K : Type} [Field K] [NumberField K] [Algebra c.F K]
    (B : GlobalTheory.CM.PAT H (Sp (𝓞 K))) (T : CDVR) (iK : K →+* T.Fr) (ρV : 𝓞 K →+* T.V)
    (hρV : (algebraMap T.V T.Fr).comp ρV = iK.comp (algebraMap (𝓞 K) K)) (ρ : E →+* ℂ) (tt : 𝓞 E →+* 𝓞 K)
    (htt : ∀ a, ((tt a : 𝓞 K) : K) = algebraMap c.F K (embK c ρ a)) (G : SAB H (Sp T.V)) (n : SABMap G B.t (spMap ρV))
    (u₀ : epsR (𝓞 K) ⟶ B.t.G) (hu : IsTangent u₀) (he : ∀ a, IsLieComb ![tt a] ![u₀] (u₀ ≫ B.t.act.act a))
    (W : epsOver T.V T.V ⟶ G.G) (hW : W.left ≫ n.φ = spMap (Formalism.L2.Pj.dualMap ρV) ≫ u₀.left) :
    IsTan W ∧ IsEigV c (iK.comp (algebraMap c.F K)) G ρ W := by sorry
