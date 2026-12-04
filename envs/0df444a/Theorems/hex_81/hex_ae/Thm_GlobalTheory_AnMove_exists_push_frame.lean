-- Prove2me | Theorems.hex_81.hex_ae.Thm_GlobalTheory_AnMove_exists_push_frame
-- name    : GlobalTheory.AnMove.exists_push_frame
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:49:54.793748+00:00
-- url     : https://prove2.me/theorems/81aea2e5-fde9-5edf-a2bd-f59f9bfbc3f3
-- title:
--   An Move: exists push frame
-- statement:
--   The An Move construction uses the exists push frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPushFrame.lean#L23-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPushFrame.lean#L23-L63

import Mathlib
import Definitions.hex_a7.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasWitness
import Definitions.hex_8e.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AnFibLift
import Definitions.hex_a1.hex_44.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FrMoveValues
import Definitions.hex_a5.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_HolPairA
import Definitions.hex_59.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPushFrame
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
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
open AlgebraicGeometry CategoryTheory NumberField Matrix MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.FrameEquiv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
open GlobalTheory GlobalTheory.AnMove
open GlobalTheory.Dict.Lift
open scoped MonObj

theorem GlobalTheory.AnMove.exists_push_frame {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {Y : Scheme.{0}} {L : LB Y}
    (hL : L.IsLB) (φ : Y ⟶ Y) (O : L.ι → L.ι → Y.Opens) (ω : ∀ i j, Γ(Y, O i j))
    (hO : ∀ i j (p : Sp ℂ ⟶ Y), ⊤ ≤ p ⁻¹ᵁ O i j ↔ (⊤ ≤ (p ≫ φ) ⁻¹ᵁ L.U i ∧ ⊤ ≤ p ⁻¹ᵁ L.U j))
    (hne : ∀ i j (p : Sp ℂ ⟶ Y), ⊤ ≤ p ⁻¹ᵁ O i j → valAt' p (O i j) (ω i j) ≠ 0)
    (hg : ∀ i j i' j' (p : Sp ℂ ⟶ Y), ⊤ ≤ p ⁻¹ᵁ O i j → ⊤ ≤ p ⁻¹ᵁ O i' j' →
      valAt' p (O i j) (ω i j) * valAt' p (L.U j ⊓ L.U j') (L.g j j').val =
        valAt' (p ≫ φ) (L.U i ⊓ L.U i') (L.g i i').val * valAt' p (O i' j') (ω i' j'))
    (e : V → (Sp ℂ ⟶ Y)) (hol : IsHolTo Set.univ e) (fr : L.ι → V → ℂ)
    (fr_hol : ∀ j, DifferentiableOn ℂ (fr j) {z | ⊤ ≤ e z ⁻¹ᵁ L.U j})
    (fr_ne : ∀ j z, ⊤ ≤ e z ⁻¹ᵁ L.U j → fr j z ≠ 0)
    (fr_g : ∀ j j' z, ⊤ ≤ e z ⁻¹ᵁ (L.U j ⊓ L.U j') →
      fr j z = valAt' (e z) (L.U j ⊓ L.U j') (L.g j j').val * fr j' z) :
    ∃ fr' : L.ι → V → ℂ, (∀ i, DifferentiableOn ℂ (fr' i) {z | ⊤ ≤ (e z ≫ φ) ⁻¹ᵁ L.U i}) ∧
      (∀ i z, ⊤ ≤ (e z ≫ φ) ⁻¹ᵁ L.U i → fr' i z ≠ 0) ∧
      (∀ i i' z, ⊤ ≤ (e z ≫ φ) ⁻¹ᵁ (L.U i ⊓ L.U i') →
        fr' i z = valAt' (e z ≫ φ) (L.U i ⊓ L.U i') (L.g i i').val * fr' i' z) ∧
      ∀ i j z, ⊤ ≤ (e z ≫ φ) ⁻¹ᵁ L.U i → ⊤ ≤ e z ⁻¹ᵁ L.U j →
        fr' i z = valAt' (e z) (O i j) (ω i j) * fr j z := by sorry
