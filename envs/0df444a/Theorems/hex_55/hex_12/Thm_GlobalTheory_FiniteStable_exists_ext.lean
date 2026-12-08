-- Prove2me | Theorems.hex_55.hex_12.Thm_GlobalTheory_FiniteStable_exists_ext
-- name    : GlobalTheory.FiniteStable.exists_ext
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T05:46:25.884648+00:00
-- url     : https://prove2.me/theorems/55120885-647e-50ac-9d0e-6f1115f01159
-- title:
--   Finite Stable: exists ext
-- statement:
--   The Finite Stable construction uses the exists ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsStableOfNoBoundary.lean#L50-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsStableOfNoBoundary.lean#L50-L69

import Mathlib
import Definitions.hex_0c.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CmHostRootComplexEqPmSqrt
import Definitions.hex_a6.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSemiAbelianTripleMapExtendingModelMap
import Definitions.hex_ba.hex_80.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueLiftOfDensePart
import Definitions.hex_8b.hex_79.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SemiAbelianHomExtensionDvr
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsStableOfNoBoundary
import Theorems.hex_ea.hex_ba.Thm_GlobalTheory_ArcPointDescent_exists_ext
import Theorems.hex_d2.hex_4a.Thm_GlobalTheory_Ex_IntVal_exists_ext
import Theorems.hex_53.hex_bc.Thm_GlobalTheory_Ex_UnitNorm_exists_ext
import Theorems.hex_ba.hex_99.Thm_GlobalTheory_Ex_UnitVal_exists_ext
import Theorems.hex_1c.hex_05.Thm_GlobalTheory_NormGlue_exists_ext
import Theorems.hex_75.hex_fc.Thm_GlobalTheory_PolyNorm_exists_ext
import Theorems.hex_d8.hex_04.Thm_GlobalTheory_SS_Dil_exists_ext
import Theorems.hex_5b.hex_2b.Thm_GlobalTheory_SS_PlacesExt_exists_ext
import Theorems.hex_b2.hex_8f.Thm_GlobalTheory_ValuesExist_exists_ext
import Theorems.hex_c7.hex_95.Thm_GlobalTheory_ZH_GeoModel_exists_ext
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
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.Models
open GlobalTheory GlobalTheory.FiniteStable
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}

theorem GlobalTheory.FiniteStable.exists_ext {U : Scheme.{0}} {F O : Type} [Field F] [CommRing O]
    {c : U ⟶ Sp F} {t : SAB H U} {β : O →+* F} (C : Cpt c t β) (hβ : IsDedFrac β) (hO : Algebra.FiniteType ℤ O)
    (hs : IsFinite C.s) (γ : F →+* F) (γ₀ : O →+* O) (hγ : ∀ x, β (γ₀ x) = γ (β x)) (r : U ⟶ U)
    (hr : r ≫ c = c ≫ spMap γ) : ∃ ρ : C.X ⟶ C.X, ρ ≫ C.s = C.s ≫ spMap γ₀ ∧ C.j ≫ ρ = r ≫ C.j := by sorry
