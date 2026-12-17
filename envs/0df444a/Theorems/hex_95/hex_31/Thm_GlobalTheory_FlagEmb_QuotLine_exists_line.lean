-- Prove2me | Theorems.hex_95.hex_31.Thm_GlobalTheory_FlagEmb_QuotLine_exists_line
-- name    : GlobalTheory.FlagEmb.QuotLine.exists_line
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:19:52.123916+00:00
-- url     : https://prove2.me/theorems/95319e87-dd78-55e0-ac98-b8de96615f40
-- title:
--   Quot Line: exists line
-- statement:
--   The Quot Line construction uses the exists line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PreModelChartFrame.lean#L146-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PreModelChartFrame.lean#L146-L208

import Mathlib
import Definitions.hex_df.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameCover
import Definitions.hex_d9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIsClosedEmbeddingOfAffine
import Definitions.hex_0f.hex_60.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PreModelChartFrame
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_b4.hex_6b.Thm_GlobalTheory_SS_OrdMono_chart
import Theorems.hex_04.hex_63.Thm_GlobalTheory_Specialise_HasCoords_chart
import Theorems.hex_c4.hex_e2.Thm_GlobalTheory_UU_Transl_exists_line
import Theorems.hex_71.hex_de.Thm_GlobalTheory_ZH_PowSec_GV_chart
import Theorems.hex_94.hex_eb.Thm_GlobalTheory_ZH_PowSec_Ratio_chart
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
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
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.ProjSpace GlobalTheory.FlagEmb
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.Points
open GlobalTheory GlobalTheory.FlagEmb GlobalTheory.FlagEmb.QuotLine

theorem GlobalTheory.FlagEmb.QuotLine.exists_line {X Z : Scheme.{0}} (π : Z ⟶ X) (L : FinLB X) {O : Type} [CommRing O] {N₀ N₁ : ℕ}
    (g₀ : Z ⟶ PSpace O N₀) (g₁ : Z ⟶ PSpace O N₁) {A : Type} (U : A → Z.affineOpens) (ι : A → Fin L.n)
    (hU : ∀ a, (U a).1 ≤ π ⁻¹ᵁ L.U (ι a)) (c : ∀ a, O →+* Γ(Z, (U a).1)) (v₀ : ∀ a, Fin (N₀ + 1) → Γ(Z, (U a).1))
    (v₁ : ∀ a, Fin (N₁ + 1) → Γ(Z, (U a).1)) (e₀ : ∀ a, ∃ hv, (U a).2.fromSpec ≫ g₀ = pt (c a) (v₀ a) hv)
    (e₁ : ∀ a, ∃ hv, (U a).2.fromSpec ≫ g₁ = pt (c a) (v₁ a) hv) :
    ∃ (L' : FinLB Z) (ix : Fin L'.n → Fin L.n) (q₀ : Fin L'.n → Fin (N₀ + 1)) (q₁ : Fin L'.n → Fin (N₁ + 1))
      (r : ∀ (a : A) (i : Fin L'.n), Γ(Z, (U a).1 ⊓ L'.U i)ˣ),
      (∀ i, L'.U i ≤ π ⁻¹ᵁ L.U (ix i) ⊓ (g₀ ⁻¹ᵁ chart _ _ (q₀ i) ⊓ g₁ ⁻¹ᵁ chart _ _ (q₁ i))) ∧
      (∀ (k : Type) [Field k] (w : Sp k ⟶ Z) a i i', ⊤ ≤ w ⁻¹ᵁ ((U a).1 ⊓ (L'.U i ⊓ L'.U i')) →
        valF w _ (r a i').val = valF w _ (L'.g i i').val * valF w _ (r a i).val) ∧
      ∀ (k : Type) [Field k] a i (φ : Γ(Z, (U a).1) →+* k), ⊤ ≤ (spMap φ ≫ (U a).2.fromSpec) ⁻¹ᵁ L'.U i →
        valF (spMap φ ≫ (U a).2.fromSpec) _ (r a i).val *
          (valF ((spMap φ ≫ (U a).2.fromSpec) ≫ π) _ (L.g (ix i) (ι a)).val * φ (v₁ a (q₁ i))) = φ (v₀ a (q₀ i)) := by sorry
