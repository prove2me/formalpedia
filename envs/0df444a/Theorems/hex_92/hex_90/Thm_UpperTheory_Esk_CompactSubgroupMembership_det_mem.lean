-- Prove2me | Theorems.hex_92.hex_90.Thm_UpperTheory_Esk_CompactSubgroupMembership_det_mem
-- name    : UpperTheory.Esk.CompactSubgroupMembership.det_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T16:05:47.453371+00:00
-- url     : https://prove2.me/theorems/9290269c-a6dd-5afe-a8d2-ebee41457b9a
-- title:
--   Compact Subgroup Membership: det mem
-- statement:
--   The Compact Subgroup Membership construction uses the det mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/RealArchimedeanBounds/IntegralTransvectionMemSlIntegersConjugateZero.lean#L90-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/RealArchimedeanBounds/IntegralTransvectionMemSlIntegersConjugateZero.lean#L90-L92

import Definitions.hex_e9.hex_12.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_RealArchimedeanBounds_ATrans
import Definitions.hex_30.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_KLevTop
import Definitions.hex_0d.hex_81.Def_GroundTheory_AutomorphicForms_StrongApproximationSLDense
import Definitions.hex_47.hex_e1.Def_GroundTheory_GlobalFields_Adele_Topology
import Definitions.hex_91.hex_15.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_RealArchimedeanBounds_IntegralTransvectionMemSlIntegersConjugateZero
import Theorems.hex_03.hex_8a.Thm_Formalism_FourierDecayAlt_P_A5x6_det_mem
import Theorems.hex_bd.hex_5c.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_Lim_det_mem
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_fa.hex_d9.Thm_Formalism_L2_LamCM_A2_det_mem
import Theorems.hex_6a.hex_33.Thm_Formalism_L2_SG_NGCut_LeadingMinorIntegrality_det_mem
import Theorems.hex_b2.hex_d1.Thm_Formalism_L2_SG_Pf_G1_det_mem
import Theorems.hex_63.hex_cc.Thm_GlobalTheory_FrameCmp_TraitCmp_det_mem
import Theorems.hex_98.hex_c6.Thm_GlobalTheory_GLp_ParInd_InQ_det
import Theorems.hex_47.hex_5e.Thm_GlobalTheory_HolEval_det_mem
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_0a.hex_99.Thm_GlobalTheory_NormSum_VacInt_det_mem
import Theorems.hex_13.hex_5f.Thm_GlobalTheory_OneBasis_Places_det_mem
import Theorems.hex_95.hex_f1.Thm_GlobalTheory_SS_Ord_det_mem
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_60.hex_43.Thm_GlobalTheory_ZH_MinorBundle_det_mem
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_f9.hex_a9.Thm_PI_UnitaryApproxFinWork_det_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Base UpperTheory.V.Sd UpperTheory.V.Sd.Wc
open scoped Matrix NNReal
open UpperTheory UpperTheory.Esk UpperTheory.Esk.CompactSubgroupMembership
variable {F : Type} [Field F] [NumberField F]

theorem UpperTheory.Esk.CompactSubgroupMembership.det_mem {g : GF F} (h : ∀ i j, g.val i j ∈ Ohat F) : g.val.det ∈ Ohat F := by sorry
