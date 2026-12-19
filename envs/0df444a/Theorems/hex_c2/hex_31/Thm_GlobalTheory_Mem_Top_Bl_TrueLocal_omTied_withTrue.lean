-- Prove2me | Theorems.hex_c2.hex_31.Thm_GlobalTheory_Mem_Top_Bl_TrueLocal_omTied_withTrue
-- name    : GlobalTheory.Mem.Top.Bl.TrueLocal.omTied_withTrue
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T07:24:39.209083+00:00
-- url     : https://prove2.me/theorems/c2315231-af24-5a43-918a-5c688f0da77d
-- title:
--   True Local: om Tied with True
-- statement:
--   The True Local construction uses the om Tied with True property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsGIs.lean#L51-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsGIs.lean#L51-L67

import Mathlib
import Definitions.hex_92.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsTiedOfIsRecG
import Definitions.hex_7e.hex_de.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotConditionOfFalse
import Definitions.hex_6b.hex_06.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_WithTrue
import Definitions.hex_97.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsRecGOfIsLocalFamily
import Definitions.hex_fb.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOrderThree
import Definitions.hex_c2.hex_16.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColumnLayerConditionsTrueColumnsLaterStages
import Definitions.hex_94.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsStandardColumnComparisonsTrueColumnsStatement
import Definitions.hex_b0.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFullHermitianColumnsTrueColumnsStatement
import Definitions.hex_92.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdditiveCharacterTypePrimesValuesCoefficientFielStatement
import Definitions.hex_84.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VolumesAgreeAdelicOfTrueVolumeStatement
import Definitions.hex_28.hex_5b.Def_Formalism_LocalToGlobal_BesselHermitianTheta_Joints
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_54.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGIs
import Theorems.hex_2c.hex_d8.Thm_Formalism_L2_Col_SameAt_refl
import Theorems.hex_ea.hex_a7.Thm_Formalism_L2_Host_HostTied_embE
import Theorems.hex_34.hex_d5.Thm_Formalism_MainNotions_PlaneGram_TwistData_SameBlockAlt_refl
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_32.hex_1a.Thm_GlobalTheory_EX_Pt_Same_refl
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl
import Theorems.hex_92.hex_61.Thm_GlobalTheory_LocalQuad_HermClass_Congr_refl
import Theorems.hex_7e.hex_6b.Thm_GlobalTheory_LvT_Shared_refl
import Theorems.hex_ba.hex_44.Thm_GlobalTheory_ThetaMove_Dom_refl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.Mem.Top.Bl.TrueLocal
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.Mem.Per GlobalTheory.Glob GlobalTheory.Mem.TruePeriods GlobalTheory.Mem.PeriodTie
open GlobalTheory.Mem.Top.ColOwe GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC
set_option maxHeartbeats 1000000

theorem GlobalTheory.Mem.Top.Bl.TrueLocal.omTied_withTrue {B : Base} {C : Cols B} (hF : FieldOK B.host B.embLL B.embE) (hc : B.host.ccK = ⊤) {δ : ℂ}
    (h : Th.IsDiscriminantTwelfthRootOfIdealLattice B.host ⊤ δ) (Z : Later B C) (hZ : Z.G.gx = Per.trueGx B.host B.embLL B.embE (Equiv.refl _)) :
    Formalism.L2.GlobalTheoryTheory.OmegaCompatible (recOf Z) δ := by sorry
