-- Prove2me | Theorems.hex_77.hex_76.Thm_P2M_GlobalTheory_VB_isVB_cokernel_sat__of_split_e4a5b9b842d0
-- name    : P2M_GlobalTheory_VB_isVB_cokernel_sat__of_split_e4a5b9b842d0
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:06:41.119371+00:00
-- url     : https://prove2.me/theorems/777684bc-340b-5e74-8272-a3871ba060be
-- title:
--   P2 M Global Theory VB is VB cokernel sat  of split e4a5b9b842d0: P2 M Global Theory VB is VB cokernel sat  of split e4a5b9b842d0
-- statement:
--   The P2 M Global Theory VB is VB cokernel sat  of split e4a5b9b842d0 construction uses the P2 M Global Theory VB is VB cokernel sat  of split e4a5b9b842d0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SaturatedCokernelVectorBundle.lean#L56-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SaturatedCokernelVectorBundle.lean#L56-L79

import Mathlib
import Definitions.hex_14.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMemChart
import Definitions.hex_d4.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorBundleOfFreeStalks
import Definitions.hex_be.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPrincipalIdealRingStalk
import Definitions.hex_92.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SaturatedCokernelVectorBundle
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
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
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB
open GlobalTheory.Twist (resM germ_resM)
open GlobalTheory.QCoh (stalkLinear)
open GlobalTheory GlobalTheory.VB
variable {X : Scheme.{0}} [IsIntegral X] {F G : X.Modules}

theorem P2M_GlobalTheory_VB_isVB_cokernel_sat__of_split_e4a5b9b842d0 : ∀ (C : Scheme.{0}) [IsIntegral C] [IsLocallyNoetherian C] (F G : C.Modules) (r : ℕ) (φ : G ⟶ F), IsVB F (r + 1) → IsVB G 1 → Mono φ → (∀ x : C, IsPrincipalIdealRing (C.presheaf.stalk x) ∨ ∃ ρ : (F.presheaf.stalk x :) →ₗ[C.presheaf.stalk x] (G.presheaf.stalk x :), ρ ∘ₗ GlobalTheory.QCoh.stalkLinear φ x = LinearMap.id) → IsVB (Limits.cokernel (satι φ)) r := by sorry

alias «GlobalTheory».«VB».«isVB_cokernel_satι_of_split» := P2M_GlobalTheory_VB_isVB_cokernel_sat__of_split_e4a5b9b842d0
