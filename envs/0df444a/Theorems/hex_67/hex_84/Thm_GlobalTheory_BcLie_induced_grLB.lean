-- Prove2me | Theorems.hex_67.hex_84.Thm_GlobalTheory_BcLie_induced_grLB
-- name    : GlobalTheory.BcLie.induced_grLB
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T06:49:11.636722+00:00
-- url     : https://prove2.me/theorems/6784ed5a-0fd4-544f-94eb-1ab71990e1e6
-- title:
--   Bc Lie: induced gr LB
-- statement:
--   The Bc Lie construction uses the induced gr LB property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/NonemptyBunModel.lean#L93-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/NonemptyBunModel.lean#L93-L123

import Mathlib
import Definitions.hex_d3.hex_38.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ExistsIsMapToFn
import Definitions.hex_00.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFlagBundleIff
import Definitions.hex_44.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleExistsArithmeticVarietyAltAlt
import Definitions.hex_e5.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DimEqDimGrAdd
import Definitions.hex_af.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenMetricSmoothOfHodge
import Definitions.hex_40.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeMetricSmoothOffBoundary
import Definitions.hex_21.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MetricConjugationSymmetry
import Definitions.hex_9c.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeComparisonRootMetrics
import Definitions.hex_6d.hex_27.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsTrueModelOver
import Definitions.hex_46.hex_17.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsVectorBundleGluing
import Definitions.hex_7a.hex_95.Def_Development_AutomorphicArithmetic_DivisorFrames_FrameGenericChart
import Definitions.hex_93.hex_df.Def_Development_AutomorphicArithmetic_DivisorFrames_FrameGenericChartNorm
import Definitions.hex_d0.hex_8f.Def_Development_AutomorphicArithmetic_DivisorFrames_FrameGenericValuation
import Definitions.hex_2f.hex_da.Def_Development_AutomorphicArithmetic_DivisorFrames_FrameGenericIntegral
import Definitions.hex_bc.hex_f1.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsGradedSectionFlag
import Definitions.hex_1e.hex_4f.Def_Development_AutomorphicArithmetic_DivisorFrames_TrueModelChartDivisor
import Definitions.hex_2a.hex_62.Def_Development_AutomorphicArithmetic_DivisorFrames_TrueModelChartDivisorMetric
import Definitions.hex_c4.hex_d8.Def_Development_AutomorphicArithmetic_DivisorFrames_TrueModelChartDivisorAlt
import Definitions.hex_c4.hex_cc.Def_Development_AutomorphicArithmetic_DivisorFrames_FlagCompactVectorBundle
import Definitions.hex_cb.hex_1f.Def_Development_AutomorphicArithmetic_DivisorFrames_FlagConnectionAdapted
import Definitions.hex_c7.hex_49.Def_Development_AutomorphicArithmetic_DivisorFrames_IsPullbackOfUniquePoints
import Definitions.hex_83.hex_a8.Def_Development_AutomorphicArithmetic_DivisorFrames_FlagCompactTriangularOver
import Definitions.hex_40.hex_3a.Def_Development_AutomorphicArithmetic_DivisorFrames_FlagPolynomialDimension
import Definitions.hex_a4.hex_83.Def_Development_AutomorphicArithmetic_DivisorFrames_GenericFrameTrueModel
import Definitions.hex_87.hex_6f.Def_Development_AutomorphicArithmetic_DivisorFrames_SmoothFrameGeneric
import Definitions.hex_20.hex_04.Def_Development_AutomorphicArithmetic_DivisorFrames_EmbeddingBijectiveMultiplicity
import Definitions.hex_d5.hex_13.Def_Development_AutomorphicArithmetic_DivisorFrames_EigenvarietyOverFrame
import Definitions.hex_43.hex_3a.Def_Development_AutomorphicArithmetic_DivisorFrames_EigenvarietyOverFrameAlt
import Definitions.hex_ae.hex_8e.Def_Development_AutomorphicArithmetic_LocalEmbeddings_NonemptyBunModel
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_aa.hex_5b.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_dual
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_7e.hex_0d.Thm_GlobalTheory_ArInt_Model_IsConst_dual
import Theorems.hex_0c.hex_67.Thm_GlobalTheory_ChowHt_IsChowFormInt_pos
import Theorems.hex_a5.hex_be.Thm_GlobalTheory_CompHt_IsImageDeg_pos
import Theorems.hex_d8.hex_84.Thm_GlobalTheory_CoverNorm_Norms_dual
import Theorems.hex_50.hex_e6.Thm_GlobalTheory_GLq_LabelModel_pos
import Theorems.hex_13.hex_66.Thm_GlobalTheory_HermFrame_IsHermFrame_dual
import Theorems.hex_b7.hex_b6.Thm_GlobalTheory_IndefiniteRowSideFullHecke_IsotypicSignedParameters_IsFdegPar_pos
import Theorems.hex_0e.hex_ad.Thm_GlobalTheory_IsSmoothBlowupSeq_single
import Theorems.hex_0b.hex_75.Thm_GlobalTheory_LieVB_IsEigenProj_dual
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_83.hex_0e.Thm_GlobalTheory_Weight_IsConj_dual
import Theorems.hex_16.hex_58.Thm_GlobalTheory_Weight_IsSmooth_dual
import Theorems.hex_99.hex_b8.Thm_ReciprocityTheory_L2DbarEstimates_I_dual

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.VB GlobalTheory.TangentOrigin GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.LineNorm GlobalTheory.BcLie GlobalTheory.CovTest GlobalTheory.Mean4O GlobalTheory.Cartier GlobalTheory.TrueCx
open scoped ComplexOrder
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BcLie
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {F : Type} [Field F] [NumberField F] {e : F ≃+* c.F}
variable {O : Type} [CommRing O] {β : O →+* c.F} {Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β}

theorem GlobalTheory.BcLie.induced_grLB (C : FlagCpt Z e) (N : GlobalTheory.TrueGeo.Model C.Y) (τ : E →+* ℂ) (M : N.X.Modules) (dual : Bool)
    (A : Chart M (Dw.mult τ) → Matrix _ _ C.Y.Fn) (fl : Vert.Flag M (Dw.mult τ)) (i : Fin (Dw.mult τ)) (kind : ℕ → Bool)
    (hk : ∀ p, kind p = false) (Ro : Option ℝ) (G : ∀ σ : c.F →+* ℂ, EigMet Z σ) (h : VMetric N.p M (Dw.mult τ))
    (hh : h.IsCInf) (hm : Mets C (cxSt F)) (hG : ∀ σ n, hm Ro σ n = C.met (G (embOf e σ)) n)
    (h₁ : IsLie C.f0 τ N.j dual A) (h₂ : IsLat C.f0 τ N.j dual A) (h₃ : IsMet C.f0 τ N.j dual A G h)
    (h₄ : IsFlag (genericPt C.Y ≫ N.j) dual A fl) :
    (adlOf C hm (Finsupp.single (kind, Ro, Sum.inl (τ, (pos dual i : ℕ))) (cond dual (-1) 1))).Induced N
      (VMetric.grLB fl i hh) 1 0 := by sorry
