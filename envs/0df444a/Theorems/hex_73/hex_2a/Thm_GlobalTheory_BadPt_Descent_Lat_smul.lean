-- Prove2me | Theorems.hex_73.hex_2a.Thm_GlobalTheory_BadPt_Descent_Lat_smul
-- name    : GlobalTheory.BadPt.Descent.Lat.smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:39:51.499822+00:00
-- url     : https://prove2.me/theorems/732a9a6a-8afa-539e-bc71-ed0265f1534c
-- title:
--   Lat: smul
-- statement:
--   The Lat construction uses the smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeExtensionCompleteToDvr.lean#L35-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeExtensionCompleteToDvr.lean#L35-L38

import Mathlib
import Definitions.hex_b4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLatticesComplete
import Definitions.hex_1f.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClsDivPullEqVPull
import Definitions.hex_40.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackPreservesLineBundleFlag
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_af.hex_60.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndSurjectiveAppOfExactOfEpi
import Definitions.hex_5f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeExtensionCompleteToDvr
import Theorems.hex_03.hex_70.Thm_GlobalTheory_Cartier_IsDivOfForm_smul
import Theorems.hex_5e.hex_e5.Thm_GlobalTheory_ConstLie_Tr_smul
import Theorems.hex_88.hex_57.Thm_GlobalTheory_CrysConn_IsConn_smul
import Theorems.hex_2b.hex_07.Thm_GlobalTheory_Ex_OneGen_ThG_smul
import Theorems.hex_9b.hex_ec.Thm_GlobalTheory_FamGerm_Pt1_Transl_smul
import Theorems.hex_63.hex_3f.Thm_GlobalTheory_FormalPoint_IsPointOf_smul
import Theorems.hex_07.hex_92.Thm_GlobalTheory_GeomPointSections_PullRel_smul
import Theorems.hex_f4.hex_e0.Thm_GlobalTheory_HasTriangularWeight_smul
import Theorems.hex_52.hex_3f.Thm_GlobalTheory_IsSiegel_smul
import Theorems.hex_fa.hex_30.Thm_GlobalTheory_LogDR_IsNabla_smul
import Theorems.hex_30.hex_15.Thm_GlobalTheory_MoveCalc_Carry_smul
import Theorems.hex_2c.hex_bb.Thm_GlobalTheory_PDivGroup_TorsionTower_LieCorr_smul
import Theorems.hex_60.hex_08.Thm_GlobalTheory_PolFan_IsFine_smul
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward
import Theorems.hex_39.hex_b7.Thm_GlobalTheory_ProjVar_Var_HasVal_smul
import Theorems.hex_7e.hex_c0.Thm_GlobalTheory_QCoh_pullbackSections_smul
import Theorems.hex_25.hex_79.Thm_GlobalTheory_QCoh_pullback_map_app_pullbackSections
import Theorems.hex_0a.hex_bf.Thm_GlobalTheory_QCoh_res_pullbackSections
import Theorems.hex_8a.hex_f1.Thm_GlobalTheory_SegreCoord_Loc_smul
import Theorems.hex_1b.hex_25.Thm_GlobalTheory_UT_CoefVal_HV_smul
import Theorems.hex_fc.hex_db.Thm_GlobalTheory_UnivBasisMove_Rel_smul
import Theorems.hex_26.hex_13.Thm_GlobalTheory_Vert_VertDiv_Extends_smul
import Theorems.hex_a9.hex_26.Thm_GlobalTheory_ZH_SecValue_ValM_smul
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry GlobalTheory.TwoSeq GlobalTheory.AbDatum GlobalTheory.DeRham GlobalTheory.AbDual GlobalTheory.ConjSeq GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.BadPt
open GlobalTheory.QCoh (pullbackSections res_pullbackSections pullback_map_app_pullbackSections pullbackSections_smul)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.BadPt GlobalTheory.BadPt.Descent
variable {R S K L : Type} [CommRing R] [CommRing S] [CommRing K] [CommRing L]
  {H H' : Type} [AddCommGroup H] [Module K H] [AddCommGroup H'] [Module L H']

theorem GlobalTheory.BadPt.Descent.Lat.smul {φ : R →+* K} {n : ℕ} {e : Fin n → H} {s : H} (c : R) (hs : Lat φ e s) :
    Lat φ e (φ c • s) := by sorry
