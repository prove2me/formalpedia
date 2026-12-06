-- Prove2me | Theorems.hex_b0.hex_e5.Thm_GlobalTheory_PolFrame_exists_frame_sq
-- name    : GlobalTheory.PolFrame.exists_frame_sq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:02:50.885471+00:00
-- url     : https://prove2.me/theorems/b0e5e088-b00f-5e74-ae97-7530b0da3cbe
-- title:
--   Pol Frame: exists frame sq
-- statement:
--   The Pol Frame construction uses the exists frame sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProductAbelianContinuousCoords.lean#L166-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProductAbelianContinuousCoords.lean#L166-L198

import Mathlib
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_c2.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionEqAndWeilIsOfIsHolTo
import Definitions.hex_b5.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_WeilIsExpRiemannForm
import Definitions.hex_52.hex_87.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsValLineLogNormAtIffEmbedding
import Definitions.hex_69.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductAbelianContinuousCoords
import Theorems.hex_a4.hex_92.Thm_GlobalTheory_ArchMetricCompare_ex_add_period
import Theorems.hex_42.hex_8c.Thm_GlobalTheory_CubeValues_ex_add_period
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_f9.hex_e0.Thm_GlobalTheory_WeilExp_le_wchart_iff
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
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Matrix Filter Topology MonoidalCategory CartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB
open scoped ContDiff
open scoped CategoryTheory.Obj MonObj
open GlobalTheory GlobalTheory.PolFrame
open GlobalTheory.ArchMetricCompare (val_iso val_g_self le_pull_iff val_pull_g ex_add_period)
open GlobalTheory.WeilExp (le_wchart_iff)
variable {X Y : Scheme.{0}}

theorem GlobalTheory.PolFrame.exists_frame_sq : ∀ (S : Scheme.{0}) (P : PPAS S) (y : Sp ℂ ⟶ S) (d : P.RiemannData y) (M : LB (P.A ⊗ P.A).left) (hM : M.IsLB), CechPic.cls M hM = P.c → ∀ x : (Fin P.g → ℂ) × (Fin P.g → ℂ) → (Sp ℂ ⟶ (P.A ⊗ P.A).left), (∀ q, x q ≫ (fst P.A P.A).left = (d.u.ex q.1).left ≫ d.φ ∧ x q ≫ (snd P.A P.A).left = (d.u.ex q.2).left ≫ d.φ) → ∃ F : M.ι → (Fin P.g → ℂ) × (Fin P.g → ℂ) → ℂ, (∀ i, ContinuousOn (F i) {q | ⊤ ≤ x q ⁻¹ᵁ M.U i}) ∧ (∀ i q, ⊤ ≤ x q ⁻¹ᵁ M.U i → F i q ≠ 0) ∧ (∀ i j q, ⊤ ≤ x q ⁻¹ᵁ (M.U i ⊓ M.U j) → F i q = valAt' (x q) (M.U i ⊓ M.U j) (M.g i j).val * F j q) ∧ ∀ (l : d.u.Λ) (i : M.ι) (z w : Fin P.g → ℂ), ⊤ ≤ x (z, w) ⁻¹ᵁ M.U i → F i (z, w) = Complex.exp (Real.pi * HermFrame.form d.H w l) * F i (z + l, w) ∧ F i (z, w) = Complex.exp (Real.pi * HermFrame.form d.H z l) * F i (z, w + l) := by sorry
