-- Prove2me | Theorems.hex_78.hex_c6.Thm_GlobalTheory_DI_StalkKer_stalkMap_surjective_ker
-- name    : GlobalTheory.DI.StalkKer.stalkMap_surjective_ker
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T12:54:03.229078+00:00
-- url     : https://prove2.me/theorems/78c60f0c-b52b-5e4a-ba79-6be1c8c30b96
-- title:
--   Stalk Ker: stalk Map surjective ker
-- statement:
--   The Stalk Ker construction uses the stalk Map surjective ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModPSquaredStalkSurjective.lean#L35-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModPSquaredStalkSurjective.lean#L35-L89

import Mathlib
import Definitions.hex_34.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLifted
import Definitions.hex_13.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtCoord
import Definitions.hex_72.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModPSquaredStalkSurjective
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace GlobalTheory GlobalTheory.DI GlobalTheory.LogDR GlobalTheory.LogPair GlobalTheory.Cartier ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.DI GlobalTheory.DI.StalkKer
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace

theorem GlobalTheory.DI.StalkKer.stalkMap_surjective_ker : ∀ (p : ℕ) [Fact p.Prime] (Y X : Scheme.{0})
    (g : Y ⟶ _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.Sp (ZMod (p ^ 2))) (f : X ⟶ _root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.Sp (ZMod p)) (π : X ⟶ Y),
    IsPullback π f g (_root_.ReciprocityTheory.ChartRestriction.G.Geo.Tor.spMap (ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p))) →
    ∀ y : X, Function.Surjective (π.stalkMap y).hom ∧
      ∀ z, (π.stalkMap y).hom z = 0 ↔ ∃ w, z = p * w := by sorry
