-- Prove2me | Theorems.hex_5b.hex_61.Thm_GlobalTheory_WeilIntegral_exists_generic_cube
-- name    : GlobalTheory.WeilIntegral.exists_generic_cube
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T23:51:02.675435+00:00
-- url     : https://prove2.me/theorems/5b61831a-6152-56f8-a581-c5bc310eeebe
-- title:
--   Weil Integral: exists generic cube
-- statement:
--   The Weil Integral construction uses the exists generic cube property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CubeValuesIntegral.lean#L118-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CubeValuesIntegral.lean#L118-L133

import Mathlib
import Definitions.hex_e6.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpecialFibreNotInClosure
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
import Definitions.hex_48.hex_22.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeTateKernel
import Definitions.hex_aa.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CubeValuesIntegral
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ChTor GlobalTheory.HTLat
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.WeilIntegral

theorem GlobalTheory.WeilIntegral.exists_generic_cube {S S' : Scheme.{0}} {A : Over S'} [GrpObj A] {G : Over S} [GrpObj G] {f : S' ⟶ S}
    {φ : A.left ⟶ G.left} (h : IsGrpPullback A G f φ) (T : Over S') (U : G.left.Opens)
    (z a b c : Over.mk (T.hom ≫ f) ⟶ G) (hc : CubeIn U z a b c) :
    ∃ z' a' b' c' : T ⟶ A, z'.left ≫ φ = z.left ∧ a'.left ≫ φ = a.left ∧ b'.left ≫ φ = b.left ∧
      c'.left ≫ φ = c.left ∧ CubeIn (φ ⁻¹ᵁ U) z' a' b' c' := by sorry
