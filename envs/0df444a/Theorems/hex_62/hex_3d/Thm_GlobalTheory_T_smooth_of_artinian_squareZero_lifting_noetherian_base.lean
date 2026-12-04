-- Prove2me | Theorems.hex_62.hex_3d.Thm_GlobalTheory_T_smooth_of_artinian_squareZero_lifting_noetherian_base
-- name    : GlobalTheory.T.smooth_of_artinian_squareZero_lifting_noetherian_base
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:47:33.238176+00:00
-- url     : https://prove2.me/theorems/623ddde7-d385-54d1-ae98-ca8b538a9965
-- title:
--   T: smooth of artinian square Zero lifting noetherian base
-- statement:
--   The T construction uses the smooth of artinian square Zero lifting noetherian base property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothOfArtinianSquareZeroLiftingNoetherianBaseStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothOfArtinianSquareZeroLiftingNoetherianBaseStatement.lean#L7-L8

import Mathlib
import Definitions.hex_f6.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothOfArtinianSquareZeroLiftingNoetherianBase
import Definitions.hex_4e.hex_69.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDefiniteDatumGoodObj
import Definitions.hex_91.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothOfArtinianSquareZeroLiftingNoetherianBaseStatement
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.smooth_of_artinian_squareZero_lifting_noetherian_base : ∀ (B : Type) [CommRing B] [IsNoetherianRing B] (X : Scheme.{0}) (s : X ⟶ Sp B), LocallyOfFiniteType s → (∀ (C C₀ : Type) [CommRing C] [IsLocalRing C] [IsArtinianRing C] [CommRing C₀] (π : C →+* C₀), Function.Surjective π → RingHom.ker π ^ 2 = ⊥ → ∀ (t : Sp C ⟶ Sp B) (x₀ : Sp C₀ ⟶ X), x₀ ≫ s = spMap π ≫ t → ∃ x : Sp C ⟶ X, spMap π ≫ x = x₀ ∧ x ≫ s = t) → Smooth s := by sorry
