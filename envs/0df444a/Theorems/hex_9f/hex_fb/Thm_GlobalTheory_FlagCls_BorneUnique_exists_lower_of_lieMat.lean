-- Prove2me | Theorems.hex_9f.hex_fb.Thm_GlobalTheory_FlagCls_BorneUnique_exists_lower_of_lieMat
-- name    : GlobalTheory.FlagCls.BorneUnique.exists_lower_of_lieMat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:34:08.609322+00:00
-- url     : https://prove2.me/theorems/9ffb7b3d-69d3-5920-b52f-8f8e9fb30af1
-- title:
--   Borne Unique: exists lower of lie Mat
-- statement:
--   The Borne Unique construction uses the exists lower of lie Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ToroidalFlagFamilyChernLimit.lean#L23-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ToroidalFlagFamilyChernLimit.lean#L23-L52

import Mathlib
import Definitions.hex_c3.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagMat
import Definitions.hex_96.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsBlockMetricDiagForm
import Definitions.hex_99.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagMatrixUniqueUpToTriangularStatement
import Definitions.hex_a4.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalFlagFamilyChernLimit
import Theorems.hex_7e.hex_0d.Thm_GlobalTheory_ArInt_Model_IsConst_dual
import Theorems.hex_13.hex_66.Thm_GlobalTheory_HermFrame_IsHermFrame_dual
import Theorems.hex_0b.hex_75.Thm_GlobalTheory_LieVB_IsEigenProj_dual
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_83.hex_0e.Thm_GlobalTheory_Weight_IsConj_dual
import Theorems.hex_16.hex_58.Thm_GlobalTheory_Weight_IsSmooth_dual
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_99.hex_b8.Thm_ReciprocityTheory_L2DbarEstimates_I_dual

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
open Formalism.BasicNotions.DV Formalism.MainNotions.WeightThresholdDefs GlobalTheory.FlagAr GlobalTheory.ShFam.Pad GlobalTheory.VB GlobalTheory.ShFam GlobalTheory.TrueGeo Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ArLieBase
open GlobalTheory.Cartier GlobalTheory.CxPts GlobalTheory.ProjVar
open GlobalTheory.FlagCls
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagCls GlobalTheory.FlagCls.BorneUnique

theorem GlobalTheory.FlagCls.BorneUnique.exists_lower_of_lieMat {K : Type} [CommRing K] {r : ℕ} (dual : Bool) {d d' T : Matrix (Fin r) (Fin r) K}
    (hd : IsUnit (lieMat dual d).det) (hd' : IsUnit (lieMat dual d').det) (hT : IsUnit T.det)
    (hl : ∀ i j, i < j → T i j = 0) (h : lieMat dual d' = T * lieMat dual d) :
    ∃ S : Matrix (Fin r) (Fin r) K, IsUnit S.det ∧ (∀ i j, i < j → S i j = 0) ∧ d' = S * d := by sorry
