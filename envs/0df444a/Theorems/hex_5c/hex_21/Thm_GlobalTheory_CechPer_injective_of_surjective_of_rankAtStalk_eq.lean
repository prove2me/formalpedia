-- Prove2me | Theorems.hex_5c.hex_21.Thm_GlobalTheory_CechPer_injective_of_surjective_of_rankAtStalk_eq
-- name    : GlobalTheory.CechPer.injective_of_surjective_of_rankAtStalk_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:11:05.494819+00:00
-- url     : https://prove2.me/theorems/5c21f9ad-fada-5c44-97ab-475707ca2f3a
-- title:
--   Cech Per: injective of surjective of rank At Stalk eq
-- statement:
--   The Cech Per construction uses the injective of surjective of rank At Stalk eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InjectiveOfSurjectiveProjectiveConstRank.lean#L9-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InjectiveOfSurjectiveProjectiveConstRank.lean#L9-L15

import Mathlib
import Definitions.hex_de.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioCover
import Definitions.hex_17.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveOfSurjectiveProjectiveConstRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.CechDR GlobalTheory.CechPer
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CechPer

theorem GlobalTheory.CechPer.injective_of_surjective_of_rankAtStalk_eq : ∀ (B M : Type) [CommRing B] [AddCommGroup M] [Module B M] (g : ℕ) (f : M →ₗ[B] (Fin g → B)), Module.Finite B M → Module.Projective B M → (∀ p : PrimeSpectrum B, Module.rankAtStalk M p = g) → Function.Surjective f → Function.Injective f := by sorry
