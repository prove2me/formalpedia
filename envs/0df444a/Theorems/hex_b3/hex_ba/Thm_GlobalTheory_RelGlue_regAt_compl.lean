-- Prove2me | Theorems.hex_b3.hex_ba.Thm_GlobalTheory_RelGlue_regAt_compl
-- name    : GlobalTheory.RelGlue.regAt_compl
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T17:15:42.556687+00:00
-- url     : https://prove2.me/theorems/b3ba925f-6ddd-5338-a758-c03547a2584f
-- title:
--   Rel Glue: reg At compl
-- statement:
--   The Rel Glue construction uses the reg At compl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelationFlagsDualAdeles.lean#L34-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelationFlagsDualAdeles.lean#L34-L44

import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_38.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NatCastNeZeroG
import Definitions.hex_6d.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReversedFlagLocalHeightLogFormula
import Definitions.hex_6e.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartRegularTriangularBaseStatement
import Definitions.hex_9f.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationPowerBoundsStatement
import Definitions.hex_33.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstantEmbeddingCoverStatement
import Definitions.hex_49.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondLatticeRegularAtPStatement
import Definitions.hex_7a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverChartLeftInverseRegularStatement
import Definitions.hex_51.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverChartMinorDecompositionStatement
import Definitions.hex_a9.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverChartLatticeTransformStatement
import Definitions.hex_0d.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverChartLatticeTransformInverseStatement
import Definitions.hex_75.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelationFlagsDualAdeles
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.WholeFlag GlobalTheory.ConstLat
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.RelGlue
variable {F : Type} [Field F] [NumberField F] {Y : Var F}

theorem GlobalTheory.RelGlue.regAt_compl {X : Scheme.{0}} [IsIntegral X] (x : X) {g : ℕ} (U : Matrix (Fin (g + g)) (Fin g) X.functionField)
    (L : Matrix (Fin g) (Fin (g + g)) X.functionField) (Ji : Matrix (Fin (g + g)) (Fin (g + g)) X.functionField)
    (hU : ∀ i j, RegAt x (U i j)) (hL : ∀ i j, RegAt x (L i j)) (hJ : ∀ i j, RegAt x (Ji i j)) :
    ∀ i j, RegAt x (ConstLat.compl U L Ji i j) := by sorry
