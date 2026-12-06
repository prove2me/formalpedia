-- Prove2me | Theorems.hex_6d.hex_8c.Thm_GlobalTheory_T_riemannForm_im_eventually_const_of_continuous_lattice
-- name    : GlobalTheory.T.riemannForm_im_eventually_const_of_continuous_lattice
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:14:25.844329+00:00
-- url     : https://prove2.me/theorems/6d8c301b-763d-5caf-aa99-926de0d5b1de
-- title:
--   T: riemann Form im eventually const of continuous lattice
-- statement:
--   The T construction uses the riemann Form im eventually const of continuous lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicAbelianLogarithmStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicAbelianLogarithmStatement.lean#L12-L13

import Mathlib
import Definitions.hex_92.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicAbelianLogarithm
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_e3.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicAbelianLogarithmStatement
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Matrix Filter Topology MonoidalCategory CartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB
open scoped ContDiff
open scoped CategoryTheory.Obj MonObj
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.riemannForm_im_eventually_const_of_continuous_lattice : ∀ (X : Scheme.{0}) (P : PPAS X) (m : ℕ) (B : Set (Fin m → ℂ)) (y : (Fin m → ℂ) → (Sp ℂ ⟶ X)) (b₀ : Fin m → ℂ) (d : ∀ b, P.RiemannData (y b)) (ε : (Fin m → ℂ) × (Fin P.g → ℂ) → (Sp ℂ ⟶ P.A.left)) (T : (Fin m → ℂ) → ((Fin P.g → ℂ) ≃L[ℂ] (Fin P.g → ℂ))) (l l' : (Fin m → ℂ) → (Fin P.g → ℂ)), IsOpen B → b₀ ∈ B → IsHolTo (B ×ˢ Set.univ) ε → (∀ b ∈ B, ∀ z, ε (b, z) = ((d b).u.ex (T b z)).left ≫ (d b).φ) → ContinuousOn l B → ContinuousOn l' B → (∀ b ∈ B, T b (l b) ∈ (d b).u.Λ ∧ T b (l' b) ∈ (d b).u.Λ) → ∀ᶠ b in nhds b₀, (HermFrame.form (d b).H (T b (l b)) (T b (l' b))).im = (HermFrame.form (d b₀).H (T b₀ (l b₀)) (T b₀ (l' b₀))).im := by sorry
