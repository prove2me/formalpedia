-- Prove2me | Theorems.hex_7a.hex_d1.Thm_P2M_GlobalTheory_UPel_HT_RepTangent_spMap_id__a6b4f1adaf0b
-- name    : P2M_GlobalTheory_UPel_HT_RepTangent_spMap_id__a6b4f1adaf0b
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T05:41:38.207536+00:00
-- url     : https://prove2.me/theorems/7ad14f62-10bc-52ed-b790-7edea5f34f31
-- title:
--   P2 M Global Theory UPel HT Rep Tangent sp Map id  a6b4f1adaf0b: P2 M Global Theory UPel HT Rep Tangent sp Map id  a6b4f1adaf0b
-- statement:
--   The P2 M Global Theory UPel HT Rep Tangent sp Map id  a6b4f1adaf0b construction uses the P2 M Global Theory UPel HT Rep Tangent sp Map id  a6b4f1adaf0b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniversalTangentHarrisTaylorRepresentingFa.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniversalTangentHarrisTaylorRepresentingFa.lean#L18-L19

import Mathlib
import Definitions.hex_4b.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToRepFam
import Definitions.hex_ce.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorObjectMapsComposeCancel
import Definitions.hex_63.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniversalFirstOrderDeformationHarrisTaylorStatement
import Definitions.hex_6a.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHarrisTaylorObjectPullbackAlongStatement
import Definitions.hex_0a.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniversalTangentHarrisTaylorRepresentingFa
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_82.hex_8d.Thm_GlobalTheory_MumFam_LinHom_id
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_da.hex_01.Thm_P2M_Formalism_MainNotions_ModuliIntegralCharts_H1_JetTr_spMap_id__32fc6f0130a5
import Theorems.hex_9f.hex_ce.Thm_P2M_GlobalTheory_DualOpen_SmallExt_spMap_id__8b007baf91a9
import Theorems.hex_2b.hex_8f.Thm_P2M_GlobalTheory_Frames_ChgOf_spMap_id__05da0a6ac2da
import Theorems.hex_01.hex_2d.Thm_P2M_GlobalTheory_Frames_NonzeroGenerates_spMap_id__b5c209050a05
import Theorems.hex_a6.hex_2e.Thm_P2M_GlobalTheory_Frames_SecCalc_spMap_id__02584de24f07
import Theorems.hex_f9.hex_bb.Thm_P2M_GlobalTheory_LevActs_spMap_id__aabab4003479
import Theorems.hex_8b.hex_5b.Thm_P2M_GlobalTheory_LevelCover_spMap_id__a96cf4ec904c
import Theorems.hex_fb.hex_e7.Thm_P2M_GlobalTheory_LevelFibre_spMap_id__1667273981db
import Theorems.hex_3c.hex_e5.Thm_P2M_GlobalTheory_PowGerm_UnivJets_spMap_id__2f109eb4c8e4
import Theorems.hex_1d.hex_50.Thm_P2M_GlobalTheory_SiegelSqrt_spMap_id__da1d1c171616

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT GlobalTheory.UPel.HT.RepTangent

theorem P2M_GlobalTheory_UPel_HT_RepTangent_spMap_id__a6b4f1adaf0b (A : Type) [CommRing A] : spMap (RingHom.id A) = 𝟙 (Sp A) := by sorry

alias «GlobalTheory».«UPel».«HT».«RepTangent».«spMap_id'» := P2M_GlobalTheory_UPel_HT_RepTangent_spMap_id__a6b4f1adaf0b
