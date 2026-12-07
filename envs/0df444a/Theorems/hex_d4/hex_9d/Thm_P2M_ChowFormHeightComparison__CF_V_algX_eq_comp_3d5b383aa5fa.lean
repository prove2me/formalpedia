-- Prove2me | Theorems.hex_d4.hex_9d.Thm_P2M_ChowFormHeightComparison__CF_V_algX_eq_comp_3d5b383aa5fa
-- name    : P2M_ChowFormHeightComparison__CF_V_algX_eq_comp_3d5b383aa5fa
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T18:50:29.91102+00:00
-- url     : https://prove2.me/theorems/d49d39ff-2dcf-50cf-8d7c-67b85bb7f3bc
-- title:
--   P2 M Chow Form Height Comparison  CF V alg X eq comp 3d5b383aa5fa: P2 M Chow Form Height Comparison  CF V alg X eq comp 3d5b383aa5fa
-- statement:
--   The P2 M Chow Form Height Comparison  CF V alg X eq comp 3d5b383aa5fa construction uses the P2 M Chow Form Height Comparison  CF V alg X eq comp 3d5b383aa5fa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/ChowDegreeSection.lean#L43-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/ChowDegreeSection.lean#L43-L44

import Definitions.hex_2f.hex_d3.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_DimClosureAddOneLe
import Definitions.hex_1a.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChartResidueDegreeAlgClosedClosed
import Definitions.hex_f9.hex_78.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_ChowDegreeSection
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_c1.hex_59.Thm_P2M_GroundTheory_Global_firstInequality__66e81aacc9f0
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_e2.hex_e7.Thm_P2M_UpperTheory_Reformulated_B_ExistsValuationSubLeOne_exists_valuation_sub_le_one__2c694883c8a0
import Theorems.hex_80.hex_4f.Thm_P2M_UpperTheory_Reformulated_B_FrechetDerivEvaluation_hasFDerivAt_eval__c9547fbfe4f6
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_05.hex_d2.Thm_P2M_UpperTheory_Reformulated_B_Qi28_exists_extend__36ded2848554
import Theorems.hex_e4.hex_d9.Thm_P2M_UpperTheory_Reformulated_B_VolumePreservingUncurry_volume_preserving_uncurry__ff0a4f2b7d3b
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option linter.style.haveILetI false
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField MvPolynomial IsDedekindDomain TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Cartier
open GroundTheory.Heights₂.Heights (IsProjPrime IsHomogIdeal IsRelevant relComps localMult chowDegree reduceMod divCycle)
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.V
variable {R S : Type} [CommRing R] [CommRing S] {Z : Scheme.{0}} {p : Z ⟶ Sp R} {q : Z ⟶ Sp S} {π : R →+* S}
  {B : LB Z} {m : ℕ} {s : Fin m → B.Sec}

theorem P2M_ChowFormHeightComparison__CF_V_algX_eq_comp_3d5b383aa5fa (h : algX p ⊤ = (algX q ⊤).comp π) (U : Z.Opens) : algX p U = (algX q U).comp π := by sorry

alias «ChowFormHeightComparison₂».«CF».«V».«algX_eq_comp» := P2M_ChowFormHeightComparison__CF_V_algX_eq_comp_3d5b383aa5fa
