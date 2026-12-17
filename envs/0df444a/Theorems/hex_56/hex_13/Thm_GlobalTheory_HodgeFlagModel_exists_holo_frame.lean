-- Prove2me | Theorems.hex_56.hex_13.Thm_GlobalTheory_HodgeFlagModel_exists_holo_frame
-- name    : GlobalTheory.HodgeFlagModel.exists_holo_frame
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:54:12.792625+00:00
-- url     : https://prove2.me/theorems/5613fa2a-98a8-5307-a3be-e0bbbc274cb5
-- title:
--   Hodge Flag Model: exists holo frame
-- statement:
--   The Hodge Flag Model construction uses the exists holo frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenFrameChartOffBoundary.lean#L35-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenFrameChartOffBoundary.lean#L35-L87

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_c9.hex_15.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFramedChartExponentialToroidalModel
import Definitions.hex_8c.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelHodgeGram
import Definitions.hex_fb.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeMetricGramHolomorphicFrameForm
import Definitions.hex_27.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DivisorDecompositionFlagSteps
import Definitions.hex_3b.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocalFlagCoordinatesStatement
import Definitions.hex_e0.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHoloFrameChart
import Definitions.hex_ef.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHolomorphicFrameSliceComponentUniformisati
import Definitions.hex_c8.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HolomorphicFrameFamilyChartCoordinatesHolomorphi
import Definitions.hex_e9.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DimOpenlyImmersedVarietyEqCmTypeCardMulPq
import Definitions.hex_ee.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHolomorphicLocalInverseOfInjOn
import Definitions.hex_99.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraicEigenvectorCoordinatesHolomorphicUnifor
import Definitions.hex_9a.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsConjFsBasisOfUnitary
import Definitions.hex_ad.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenFrameChartOffBoundary
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_c1.hex_21.Thm_GlobalTheory_FibreFlat_FlatOver_source
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_f6.hex_8f.Thm_GlobalTheory_ShFam_exists_holo_frame
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.LieBase
open GlobalTheory GlobalTheory.CxPts Matrix Filter
open scoped ComplexOrder Topology
open ReciprocityTheory.L2DbarEstimates (V)
open ReciprocityTheory.ChartRestriction.G.FD (Frame mat)
open GlobalTheory GlobalTheory.HodgeFlagModel
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F} {Y : Model Xo c β}

theorem GlobalTheory.HodgeFlagModel.exists_holo_frame (T : TorModel Y) {σ : c.F →+* ℂ} (U : Formalism.L2.PjFree.Unf Xo c σ (Dw.p + Dw.q))
    (hσ : Formalism.L2.PjFree.GoodEmb c σ) (hU : Formalism.L2.PjFree.IsUnf U) (y : CxPts (genStr T.Z) σ)
    (hy : ¬ LiesIn y (genBd T.Z)) (ch : AlgChart (genStr T.Z) σ Dw.dim) (hyc : y ∈ ch.e.source) :
    ∃ (k : U.Comp) (Fr : V Dw.dim → Frame (U.X k).Ψ (Dw.p + Dw.q)), ∀ᶠ u in 𝓝 (ch.e y),
      ∃ h : Fr u ∈ (U.X k).dom, cxPt T.Z (U.un k ⟨Fr u, h⟩) = ch.e.symm u ∧ DifferentiableAt ℂ Fr u := by sorry
