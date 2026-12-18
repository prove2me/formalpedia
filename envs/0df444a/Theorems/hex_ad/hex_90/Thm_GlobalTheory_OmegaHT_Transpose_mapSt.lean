-- Prove2me | Theorems.hex_ad.hex_90.Thm_GlobalTheory_OmegaHT_Transpose_mapSt
-- name    : GlobalTheory.OmegaHT.Transpose.mapSt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T00:04:09.631479+00:00
-- url     : https://prove2.me/theorems/ad90c094-4769-5d26-a185-aea170c13918
-- title:
--   Transpose: map St
-- statement:
--   The Transpose construction uses the map St property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OmegaMapStatement.lean#L265-L279
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OmegaMapStatement.lean#L265-L279

import Mathlib
import Definitions.hex_b1.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutsSecOfIsLat
import Definitions.hex_21.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeUniquenessOfCovering
import Definitions.hex_c9.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentSectionsFormFrame
import Definitions.hex_b1.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaMapStatement
import Theorems.hex_ee.hex_b2.Thm_Formalism_IndefR_FWT_exists_ext
import Theorems.hex_ea.hex_ba.Thm_GlobalTheory_ArcPointDescent_exists_ext
import Theorems.hex_9c.hex_c9.Thm_GlobalTheory_ChainPts_LatUniq_coef_mul
import Theorems.hex_d0.hex_72.Thm_GlobalTheory_ChainPts_LatUniq_exists_ev
import Theorems.hex_bd.hex_08.Thm_GlobalTheory_ChainPts_LatUniq_exists_ext
import Theorems.hex_12.hex_b1.Thm_GlobalTheory_ChainPts_LatUniq_exists_frames
import Theorems.hex_aa.hex_a1.Thm_GlobalTheory_ChainPts_LatUniq_resM_inj
import Theorems.hex_38.hex_09.Thm_GlobalTheory_ChartFrames_exists_frames
import Theorems.hex_d2.hex_4a.Thm_GlobalTheory_Ex_IntVal_exists_ext
import Theorems.hex_53.hex_bc.Thm_GlobalTheory_Ex_UnitNorm_exists_ext
import Theorems.hex_ba.hex_99.Thm_GlobalTheory_Ex_UnitVal_exists_ext
import Theorems.hex_24.hex_f0.Thm_GlobalTheory_FormPoly_exists_ev
import Theorems.hex_75.hex_6f.Thm_GlobalTheory_FrameFinite_exists_frames
import Theorems.hex_f7.hex_c6.Thm_GlobalTheory_JetMap_mapSt
import Theorems.hex_67.hex_d1.Thm_GlobalTheory_KS_PtDual_exists_ev
import Theorems.hex_1c.hex_05.Thm_GlobalTheory_NormGlue_exists_ext
import Theorems.hex_93.hex_f8.Thm_GlobalTheory_PeriodOnto_exists_frames
import Theorems.hex_75.hex_fc.Thm_GlobalTheory_PolyNorm_exists_ext
import Theorems.hex_d8.hex_04.Thm_GlobalTheory_SS_Dil_exists_ext
import Theorems.hex_5b.hex_2b.Thm_GlobalTheory_SS_PlacesExt_exists_ext
import Theorems.hex_5b.hex_37.Thm_GlobalTheory_SectionsProduct_exists_sec_of_cover
import Theorems.hex_bc.hex_0c.Thm_GlobalTheory_TorsionZero_exists_ev
import Theorems.hex_09.hex_09.Thm_GlobalTheory_TwistLoc_exists_sec_of_cover
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_c6.hex_de.Thm_GlobalTheory_Twist_exists_sec_of_cover
import Theorems.hex_94.hex_30.Thm_GlobalTheory_Twist_sec_ext_of_cover
import Theorems.hex_0d.hex_69.Thm_GlobalTheory_UT_SmallPoint_exists_ev
import Theorems.hex_ba.hex_cf.Thm_GlobalTheory_UU_Transl_exists_frames
import Theorems.hex_b2.hex_8f.Thm_GlobalTheory_ValuesExist_exists_ext
import Theorems.hex_c7.hex_95.Thm_GlobalTheory_ZH_GeoModel_exists_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison GlobalTheory.ChainPts
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM sec_ext_of_cover exists_sec_of_cover)
open Formalism.MainNotions.DIV.Cons (intO SCF)
open GlobalTheory.ChainPts.LatUniq (resM_inj coef_mul exists_frames exists_ext exists_ev)
open GlobalTheory GlobalTheory.OmegaHT GlobalTheory.OmegaHT.Transpose

theorem GlobalTheory.OmegaHT.Transpose.mapSt : MapSt := by sorry
