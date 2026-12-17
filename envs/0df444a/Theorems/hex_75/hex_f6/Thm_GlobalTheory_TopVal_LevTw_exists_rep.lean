-- Prove2me | Theorems.hex_75.hex_f6.Thm_GlobalTheory_TopVal_LevTw_exists_rep
-- name    : GlobalTheory.TopVal.LevTw.exists_rep
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T04:04:00.616955+00:00
-- url     : https://prove2.me/theorems/75f638c0-669c-5fca-a6e4-8bf5f7359bfe
-- title:
--   Lev Tw: exists rep
-- statement:
--   The Lev Tw construction uses the exists rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LevelCharacterTwistedClass.lean#L156-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/LevelCharacterTwistedClass.lean#L156-L162

import Mathlib
import Definitions.hex_7b.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PeriodSingle
import Definitions.hex_d7.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MovedReadingSameMapsBaseReadingAgrees
import Definitions.hex_1f.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevIsReadsTw
import Definitions.hex_95.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LevelCharacterEqOneOfDeepAtSplitBadPlace
import Definitions.hex_e9.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LevelCharacterTrivialNearOneOfLocalBadPlaces
import Definitions.hex_b5.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_EventuallyNhdsOneAdelicMatrixCongruentOneAtPrime
import Definitions.hex_fd.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ColsStdOfBWit
import Definitions.hex_0a.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBadPrimeOverBadPlaceOfChain
import Definitions.hex_26.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinAfMemIntUIff
import Definitions.hex_16.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SubOneMemMapOfEq
import Definitions.hex_0b.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOfStarEq
import Definitions.hex_87.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LevelCharacterTwistedClass
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_cb.hex_c1.Thm_Formalism_HC_D7_exists_rep
import Theorems.hex_c2.hex_1f.Thm_Formalism_HermitianLattices_Ext_L3_QuadAdj_exists_rep
import Theorems.hex_25.hex_f5.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_exists_rep
import Theorems.hex_eb.hex_1d.Thm_Formalism_MainNotions_LatticeVariant_exists_rep
import Theorems.hex_9c.hex_7a.Thm_GlobalTheory_BesselCompare_exists_rep
import Theorems.hex_d3.hex_18.Thm_GlobalTheory_CompactDS_HasModel_exists_rep
import Theorems.hex_91.hex_1f.Thm_GlobalTheory_GroupGlue_exists_rep
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_b9.hex_44.Thm_GlobalTheory_LevelCover_exists_rep
import Theorems.hex_fb.hex_f3.Thm_GlobalTheory_LocLanglands_Laws_exists_rep
import Theorems.hex_6f.hex_60.Thm_GlobalTheory_MatchParts_exists_rep
import Theorems.hex_ce.hex_32.Thm_GlobalTheory_MonoEigen_exists_rep
import Theorems.hex_31.hex_f4.Thm_GlobalTheory_PadicFourierLattice_exists_rep
import Theorems.hex_ab.hex_e2.Thm_GlobalTheory_PerfectPairing_exists_rep
import Theorems.hex_7d.hex_85.Thm_GlobalTheory_PointUnif_IsExp_exists_rep
import Theorems.hex_d1.hex_c5.Thm_GlobalTheory_SimLift_exists_rep
import Theorems.hex_5a.hex_01.Thm_GlobalTheory_ThetaRational_exists_rep
import Theorems.hex_fd.hex_10.Thm_GlobalTheory_TwistPlaces_exists_rep
import Theorems.hex_f7.hex_e8.Thm_GlobalTheory_UU_Weight_exists_rep
import Theorems.hex_0c.hex_50.Thm_GlobalTheory_WeightPoint_exists_rep
import Theorems.hex_03.hex_8f.Thm_GlobalTheory_WeilDeligne_WD_exists_rep
import Theorems.hex_06.hex_65.Thm_GlobalTheory_ZH_WeightZeroUnit_exists_rep
import Theorems.hex_f1.hex_e1.Thm_GlobalTheory_ZJ_KerSubgroup_exists_rep
import Theorems.hex_f8.hex_7d.Thm_PI_QnHermHaar_starE
import Theorems.hex_32.hex_ff.Thm_PI_Residue_exists_rep
import Theorems.hex_38.hex_dc.Thm_ReciprocityTheory_ChartRestriction_DS_HW_KType_exists_rep
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TopVal GlobalTheory.TopVal.LevTw
open NumberField IsDedekindDomain Formalism.BasicNotions _root_.Formalism.L2.Col Formalism.L2.DIV Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.AdT Matrix GlobalTheory.EX
open Formalism.IndefR Formalism.IndefR.Links
open scoped TensorProduct
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
variable {B : Base} {X : PreX B.toPre} (I : TC B X)

theorem GlobalTheory.TopVal.LevTw.exists_rep {E : Type} [Field E] [NumberField E] (P : HeightOneSpectrum (𝓞 E)) (x : (𝓞 E ⧸ P.asIdeal)ˣ) :
    ∃ (b : 𝓞 E) (k : Eˣ), (k : E) = b ∧ (x : 𝓞 E ⧸ P.asIdeal) = Ideal.Quotient.mk P.asIdeal b := by sorry
