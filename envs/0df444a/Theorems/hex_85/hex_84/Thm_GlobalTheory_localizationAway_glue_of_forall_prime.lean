-- Prove2me | Theorems.hex_85.hex_84.Thm_GlobalTheory_localizationAway_glue_of_forall_prime
-- name    : GlobalTheory.localizationAway_glue_of_forall_prime
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:48:13.478788+00:00
-- url     : https://prove2.me/theorems/8584654d-5e5b-5fe8-a238-6c7dc7adc2d8
-- title:
--   Global Theory: localization Away glue of forall prime
-- statement:
--   The Global Theory construction uses the localization Away glue of forall prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledMaximalCompactProduct.lean#L13-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoubledMaximalCompactProduct.lean#L13-L29

import Mathlib
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsMulVal
import Definitions.hex_d6.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubledMaximalCompactProduct
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField WithConv
open scoped TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.PerfdLat GlobalTheory.GroupBplus GlobalTheory.GroupBplus.Aff
open Coalgebra Bialgebra
open GlobalTheory.DeRham (spOver spOver_comp)
attribute [local instance] Over.cartesianMonoidalCategory

theorem GlobalTheory.localizationAway_glue_of_forall_prime : ∀ (B : Type) [CommRing B] (s : Set B), (∀ P : PrimeSpectrum B, ∃ f ∈ s, f ∉ P.asIdeal) → ∀ v : ∀ f : s, Localization.Away (f : B), (∀ (f g : s) (D : Type) [CommRing D] [Algebra B D] (α : Localization.Away (f : B) →ₐ[B] D) (β : Localization.Away (g : B) →ₐ[B] D), α (v f) = β (v g)) → ∃ b : B, ∀ f : s, algebraMap B (Localization.Away (f : B)) b = v f := by sorry
