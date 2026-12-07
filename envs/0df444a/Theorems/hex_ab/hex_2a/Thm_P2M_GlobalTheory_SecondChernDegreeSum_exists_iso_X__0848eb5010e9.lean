-- Prove2me | Theorems.hex_ab.hex_2a.Thm_P2M_GlobalTheory_SecondChernDegreeSum_exists_iso_X__0848eb5010e9
-- name    : P2M_GlobalTheory_SecondChernDegreeSum_exists_iso_X__0848eb5010e9
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T18:48:42.1126+00:00
-- url     : https://prove2.me/theorems/ab2ab9e5-8979-5268-9b5f-a702f9c7ef8d
-- title:
--   P2 M Global Theory Second Chern Degree Sum exists iso X  0848eb5010e9: P2 M Global Theory Second Chern Degree Sum exists iso X  0848eb5010e9
-- statement:
--   The P2 M Global Theory Second Chern Degree Sum exists iso X  0848eb5010e9 construction uses the P2 M Global Theory Second Chern Degree Sum exists iso X  0848eb5010e9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCh2DegOrthSumOfExists.lean#L39-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCh2DegOrthSumOfExists.lean#L39-L61

import Mathlib
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_de.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsColimitCokernelCoforkBiprodMap
import Definitions.hex_f3.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBcFiniteOfIso
import Definitions.hex_92.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BcDensEqOfGram
import Definitions.hex_92.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueDegreeOfIsOpenImmersion
import Definitions.hex_ca.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullRegCoverIsCInf
import Definitions.hex_d6.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubmatrixSchurComplementCompatStatement
import Definitions.hex_74.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeterminantMetricIsometricStatement
import Definitions.hex_9b.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrthogonalSumPullbackIsometricStatement
import Definitions.hex_e1.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCh2DegOrthSumOfExists
import Theorems.hex_f6.hex_5f.Thm_GlobalTheory_FiniteCoh_biprod
import Theorems.hex_5d.hex_fe.Thm_GlobalTheory_QCoh_IsFlatOver_biprod
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_4d.hex_99.Thm_GlobalTheory_VB_IsVB_biprod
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
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB
open GlobalTheory GlobalTheory.SecondChernDegreeSum
open Limits VMetric
variable {k : Type} [CommRing k] {X : Scheme.{0}} {p : X ⟶ Sp k}
open VBExt HermFrame Filter Topology
open GlobalTheory.Twist (resM app_resM)
open scoped ComplexOrder
variable {S S' : ShortComplex X.Modules} {T : X.Modules} {r m s : ℕ}
  {u₁ : S'.X₁ ⟶ S.X₁} {u₂ : S'.X₂ ⟶ S.X₂} {v : T ⟶ S.X₁}

theorem P2M_GlobalTheory_SecondChernDegreeSum_exists_iso_X__0848eb5010e9 (hS : S.ShortExact) (hS' : S'.ShortExact) (w : u₁ ≫ S.f = S'.f ≫ u₂)
    [IsIso (biprod.desc u₁ v)] [IsIso (biprod.desc u₂ (v ≫ S.f))] :
    ∃ φ : S'.X₃ ≅ S.X₃, S'.g ≫ φ.hom = u₂ ≫ S.g := by sorry

alias «GlobalTheory».«SecondChernDegreeSum».«exists_iso_X₃» := P2M_GlobalTheory_SecondChernDegreeSum_exists_iso_X__0848eb5010e9
