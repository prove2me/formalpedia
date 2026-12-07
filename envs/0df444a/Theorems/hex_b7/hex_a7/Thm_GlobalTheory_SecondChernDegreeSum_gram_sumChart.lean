-- Prove2me | Theorems.hex_b7.hex_a7.Thm_GlobalTheory_SecondChernDegreeSum_gram_sumChart
-- name    : GlobalTheory.SecondChernDegreeSum.gram_sumChart
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T18:49:15.668947+00:00
-- url     : https://prove2.me/theorems/b7a7b3d5-c187-5edc-8e5f-900e4d8c7699
-- title:
--   Second Chern Degree Sum: gram sum Chart
-- statement:
--   The Second Chern Degree Sum construction uses the gram sum Chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCh2DegOrthSumOfExists.lean#L93-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCh2DegOrthSumOfExists.lean#L93-L125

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
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_f6.hex_5f.Thm_GlobalTheory_FiniteCoh_biprod
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_5d.hex_fe.Thm_GlobalTheory_QCoh_IsFlatOver_biprod
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_4d.hex_99.Thm_GlobalTheory_VB_IsVB_biprod
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_57.hex_6b.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_gram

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

theorem GlobalTheory.SecondChernDegreeSum.gram_sumChart {σ : k →+* ℂ} (hS : S.ShortExact) (w : u₁ ≫ S.f = S'.f ≫ u₂)
    [IsIso (biprod.desc u₁ v)] (φ : S'.X₃ ≅ S.X₃) (hφ : S'.g ≫ φ.hom = u₂ ≫ S.g)
    {h : Met p σ S.X₂ (r + m + s)} {h' : Met p σ S'.X₂ (r + s)}
    (e₁ : ∀ (U : X.Opens) (a b : Γ(S'.X₂, U)), ∀ y ∈ ptsIn p σ U,
      h.form (u₂.app U a) (u₂.app U b) y = h'.form a b y)
    (e₂ : ∀ (U : X.Opens) (a : Γ(S'.X₂, U)) (t : Γ(T, U)), ∀ y ∈ ptsIn p σ U,
      h.form (u₂.app U a) ((v ≫ S.f).app U t) y = 0)
    (a : AdaptedChart S' r s) (f : Fin m → Γ(T, a.U)) (hf : IsFrame f) {y : CxPts p σ}
    (hy : y ∈ ptsIn p σ a.U) :
    let K := h.gram (sumChart (u₁ := u₁) (v := v) φ hφ a f hf).frame y
    let j : Fin r ⊕ Fin s → Fin (r + m) ⊕ Fin s := Sum.map (fun a => finSumFinEquiv (Sum.inl a)) id
    K.submatrix j j = h'.gram a.frame y ∧
      (∀ x (b : Fin m), K (j x) (Sum.inl (finSumFinEquiv (Sum.inr b))) = 0 ∧
        K (Sum.inl (finSumFinEquiv (Sum.inr b))) (j x) = 0) ∧ IsUnit (subGram K).det := by sorry
