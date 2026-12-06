-- Prove2me | Theorems.hex_89.hex_e4.Thm_GlobalTheory_StalkProd_fam_res
-- name    : GlobalTheory.StalkProd.fam_res
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:19:13.950487+00:00
-- url     : https://prove2.me/theorems/89e4e760-6f79-5760-bc26-8d99ae9079fd
-- title:
--   Stalk Prod: fam res
-- statement:
--   The Stalk Prod construction uses the fam res property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FromPullbackPiMapStalkLift.lean#L75-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FromPullbackPiMapStalkLift.lean#L75-L76

import Mathlib
import Definitions.hex_06.hex_fe.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsIsoFromNormalization
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_d8.hex_12.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsLocalizedModuleGermLinearPointOfPrime
import Definitions.hex_ac.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromPullbackPiMapStalkLift
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits Opposite TensorProduct
universe u
noncomputable section
open GlobalTheory GlobalTheory.StalkProd
variable {X : Scheme.{u}}
variable (E : X → Type u) [∀ x, AddCommGroup (E x)] [∀ x, Module (X.presheaf.stalk x) (E x)]
variable {E}

theorem GlobalTheory.StalkProd.fam_res {U V : X.Opens} (i : V ⟶ U) (s : Γ(pi E, U)) (x : V) :
    fam ((pi E).presheaf.map i.op s) x = fam s ⟨x.1, i.le x.2⟩ := by sorry

attribute [defeq] GlobalTheory.StalkProd.fam_res
