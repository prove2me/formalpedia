-- Prove2me | Theorems.hex_87.hex_52.Thm_GlobalTheory_TwoLat_GrMinor_integral_iff
-- name    : GlobalTheory.TwoLat.GrMinor.integral_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T14:54:08.562495+00:00
-- url     : https://prove2.me/theorems/87529905-7ec7-50e8-bab5-3ddc8fc9294c
-- title:
--   Gr Minor: integral iff
-- statement:
--   The Gr Minor construction uses the integral iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ToroidalModelNormalSchemeExtension.lean#L312-L351
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ToroidalModelNormalSchemeExtension.lean#L312-L351

import Mathlib
import Definitions.hex_b2.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrBasis
import Definitions.hex_f0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocGrLat
import Definitions.hex_36.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSplitting
import Definitions.hex_d8.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitTorusCyclotomicPoint
import Definitions.hex_24.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveModuleRankGenericSpread
import Definitions.hex_bd.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModuliTangentFrameBaseChange
import Definitions.hex_81.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentBasisIntegerAction
import Definitions.hex_7b.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsProjectorEigenDecomposition
import Definitions.hex_b7.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentBasisActionOnModel
import Definitions.hex_2f.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsVarietyConnectedComponentGenericFibre
import Definitions.hex_cc.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagSpaceComponentUniquePointEachFlag
import Definitions.hex_42.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFlagComponentPointOverGeometricBasePoint
import Definitions.hex_d2.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalChartSectionBound
import Definitions.hex_04.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineTangentBasisLocally
import Definitions.hex_c3.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalModelNormalSchemeExtension
import Theorems.hex_8e.hex_03.Thm_GlobalTheory_AdLat_Model_integral_iff
import Theorems.hex_30.hex_46.Thm_GlobalTheory_FlagChain_IsCov_id
import Theorems.hex_6e.hex_b5.Thm_GlobalTheory_FlatDegreeCompare_integral_iff
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_ec.hex_fc.Thm_GlobalTheory_UnitTheta_integral_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagAr GlobalTheory.ShFam.Pad GlobalTheory.VB GlobalTheory.ShFam GlobalTheory.TrueGeo Formalism.L2.Pj GlobalTheory.Toroidal
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.ArLieBase
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TwoLat GlobalTheory.TwoLat.GrMinor
open Matrix GlobalTheory.ArLieBase.MaxMinor

theorem GlobalTheory.TwoLat.GrMinor.integral_iff {K : Type} [Field K] (O : Subring K) {g M s r : ℕ} {D N₁ : K} (hD : D ≠ 0) (hN : N₁ ≠ 0)
    {H : Matrix (Fin M) (Fin g) K} {P Q : Matrix (Fin g) (Fin g) K} {J : Fin s → Fin M}
    {U₁ : Matrix (Fin g) (Fin s) K} {C : Matrix (Fin M) (Fin s) K} {I : Fin r → Fin M} {C₂ : Matrix (Fin M) (Fin r) K}
    (hC : ∀ i j, C i j ∈ O) (hC₂ : ∀ i j, C₂ i j ∈ O) (e₁ : Q * U₁ = D • U₁)
    (e₂ : H.submatrix J id * U₁ = N₁ • (1 : Matrix (Fin s) (Fin s) K)) (e₃ : H * Q = C * (H.submatrix J id * Q))
    (e₄ : (H - C * H.submatrix J id) * P = C₂ * ((H - C * H.submatrix J id).submatrix I id * P))
    {w : Fin g → K} (hw : P *ᵥ w = D • w) :
    (∀ i, ((H - C * H.submatrix J id).submatrix I id *ᵥ w) i ∈ O) ↔
      ∃ v, Q *ᵥ v = D • v ∧ ∀ j, (H *ᵥ (w + v)) j ∈ O := by sorry
