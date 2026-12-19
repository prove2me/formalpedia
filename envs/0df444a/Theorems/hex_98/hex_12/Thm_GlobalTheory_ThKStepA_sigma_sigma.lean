-- Prove2me | Theorems.hex_98.hex_12.Thm_GlobalTheory_ThKStepA_sigma_sigma
-- name    : GlobalTheory.ThKStepA.sigma_sigma
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T23:28:14.547849+00:00
-- url     : https://prove2.me/theorems/98124ff3-04c2-53df-a577-e7b637e10d15
-- title:
--   Th KStep A: sigma sigma
-- statement:
--   The Th KStep A construction uses the sigma sigma property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigATripleCompatibility.lean#L25-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigATripleCompatibility.lean#L25-L31

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_6a.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermsVanishStatement
import Definitions.hex_4a.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitFunctionsAdaptedPlaneStatement
import Definitions.hex_02.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueLeviElement
import Definitions.hex_93.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigATripleCompatibility
import Theorems.hex_be.hex_9e.Thm_GlobalTheory_AdaptedPlaneBasis_sigma_sigma
import Theorems.hex_5f.hex_d3.Thm_GlobalTheory_DblSiegelInv_sigma_sigma
import Theorems.hex_07.hex_21.Thm_GlobalTheory_IsoOrthLoc_sigma_sigma
import Theorems.hex_f8.hex_49.Thm_GlobalTheory_KTowerPlane_sigma_sigma
import Theorems.hex_21.hex_64.Thm_GlobalTheory_LeviTorusExists_sigma_sigma
import Theorems.hex_7b.hex_d4.Thm_GlobalTheory_SiegelIsotr_sigma_sigma
import Theorems.hex_df.hex_65.Thm_GlobalTheory_SiegelSet_sigma_sigma
import Theorems.hex_bd.hex_64.Thm_GlobalTheory_ThK_IsoSymp_sigma_sigma
import Theorems.hex_8e.hex_75.Thm_GlobalTheory_ThK_TorusCentre_sigma_sigma
import Theorems.hex_e8.hex_71.Thm_GlobalTheory_ThK_UnipDom_Inverse_sigma_sigma
import Theorems.hex_2d.hex_17.Thm_GlobalTheory_ThK_UnipDom_PlaneMat_sigma_sigma
import Theorems.hex_8d.hex_bc.Thm_GlobalTheory_ThK_UnipDom_PlaneRatC_sigma_sigma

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory GlobalTheory.ThKStepA

theorem GlobalTheory.ThKStepA.sigma_sigma {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
    (B : Base F E) (hB : B.IsGood σ) (z : E) : σ (σ z) = z := by sorry
