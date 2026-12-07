-- Prove2me | Theorems.hex_7f.hex_fd.Thm_UpperTheory_archimedean_diagonal_matrix_exists
-- name    : UpperTheory.archimedean_diagonal_matrix_exists
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:18:35.384957+00:00
-- url     : https://prove2.me/theorems/7ffdb7d3-27a7-5d0c-879d-1a1ba914a2a5
-- title:
--   Upper Theory: archimedean diagonal matrix exists
-- statement:
--   The Upper Theory construction uses the archimedean diagonal matrix exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ArchimedeanDiagonalMatrixExists.lean#L466-L549
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ArchimedeanDiagonalMatrixExists.lean#L466-L549

import Mathlib
import Definitions.hex_51.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemThInt
import Definitions.hex_e1.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThLiftMemLiftSpace
import Definitions.hex_ae.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspW
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_86.hex_52.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilLineGoodModelPolynomial
import Definitions.hex_8a.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanLaplacianPolData
import Definitions.hex_77.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialDatumActionOfPair
import Definitions.hex_d8.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaDerivativeAlongLine
import Definitions.hex_a9.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealScalarArchimedeanAdeleSmulMatrixRealPlace
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLieElementsGenerateOneParamLines
import Definitions.hex_af.hex_4d.Def_Development_AutomorphicArithmetic_DivisorFrames_ArchimedeanDiagonalMatrixExists
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_7e.hex_56.Thm_GlobalTheory_PairingLevels_Rep_theta
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar GlobalTheory.ThK.TowerInt
open GlobalTheory.ThK.LiftConst GlobalTheory.ThK.SplitInv GlobalTheory.ThKLiftCusp GlobalTheory.ThK.SquareIntegrability
open UpperTheory.LiftDer

theorem UpperTheory.archimedean_diagonal_matrix_exists :
    GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n d : ℕ) (X : Spc F E n) (W : Spc F E d)
                 (M : Model σ X W) (χX χW : Chr F E) (om : Rep σ X W) (r s r' s' : ℕ), IsPair B M χX χW om r s r' s' →
                 ∀ (hσ : ∀ x, σ (σ x) = x) (c : E) (hc : c ≠ 0) (w : InfinitePlace F) (τ : EmbOver E w),
                   ∃ D : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] Module.End ℂ ((Fin n × Fin d → AF F) → ℂ),
                     (∀ Z, ∀ Φ ∈ schA F (Fin n × Fin d), D Z Φ ∈ schA F (Fin n × Fin d)) ∧
                     ∀ (Z : Matrix (Fin n) (Fin n) ℂ) (γ : ℝ → GAd σ (c • X.J.map σ)),
                       (∀ t, embArch σ (c • X.J.map σ) w (projArch σ (c • X.J.map σ) w (γ t)) = γ t) →
                       (∀ t, GlobalTheory.Orb.archMat σ (c • X.J.map σ) τ (projArch σ (c • X.J.map σ) w (γ t)) = NormedSpace.exp (t • Z)) →
                       ∀ Φ ∈ schA F (Fin n × Fin d), ∀ (g : UA σ X.J) (h : UA σ W.J),
                         HasDerivAt (fun t : ℝ => theta om Φ (g * (toGAd hσ X.J hc).symm (γ t)) h) (theta om (D Z Φ) g h) 0 := by sorry
