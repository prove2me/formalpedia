-- Prove2me | Theorems.hex_da.hex_11.Thm_GlobalTheory_RegCover_exists_common
-- name    : GlobalTheory.RegCover.exists_common
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T18:48:20.055232+00:00
-- url     : https://prove2.me/theorems/da11e64f-fe31-505c-84d7-23f42b496f19
-- title:
--   Reg Cover: exists common
-- statement:
--   The Reg Cover construction uses the exists common property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharZeroResidueFieldGenericPoint.lean#L32-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CharZeroResidueFieldGenericPoint.lean#L32-L81

import Mathlib
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_92.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueDegreeOfIsOpenImmersion
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_1d.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ResidueDegreeOfIsClosedImmersion_506cfde0f956a738
import Definitions.hex_50.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackPointResidueNonzeroStatement
import Definitions.hex_46.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DimensionOfDominantFlatCoverStatement
import Definitions.hex_40.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharZeroResidueFieldGenericPoint
import Theorems.hex_4f.hex_41.Thm_GlobalTheory_CommonModel_exists_common
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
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
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB
open GlobalTheory
variable {k : Type} [CommRing k] {X : Scheme.{0}} {p : X ⟶ Sp k} [IsIntegral X]
  {E : X.Modules} {r : ℕ} {h : VMetric p E r}

theorem GlobalTheory.RegCover.exists_common (hp : IsArithVar p 1) (C₁ C₂ : RegCover p) :
    ∃ (Z : Scheme.{0}) (_ : IsIntegral Z) (t₁ : Z ⟶ C₁.Y) (t₂ : Z ⟶ C₂.Y),
      t₁ ≫ C₁.ρ = t₂ ≫ C₂.ρ ∧ IsArithVar ((t₁ ≫ C₁.ρ) ≫ p) 1 ∧
      t₁ (genericPoint Z) = genericPoint C₁.Y ∧ t₂ (genericPoint Z) = genericPoint C₂.Y ∧
      t₁.residueDegree (genericPoint Z) ≠ 0 ∧ t₂.residueDegree (genericPoint Z) ≠ 0 := by sorry
