-- Prove2me | Theorems.hex_6f.hex_a7.Thm_GlobalTheory_T_mod_p_squared_stalk_surjective
-- name    : GlobalTheory.T.mod_p_squared_stalk_surjective
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T13:52:30.662377+00:00
-- url     : https://prove2.me/theorems/6fa74b79-cf5c-574b-b714-a773b70ad941
-- title:
--   T: mod p squared stalk surjective
-- statement:
--   The T construction uses the mod p squared stalk surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/NadelVanishingPairs/NadelVanishingLemmas/ModPSquaredStalkSurjective.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PublishedTheorems/NadelVanishingPairs/NadelVanishingLemmas/ModPSquaredStalkSurjective.lean#L6-L7

import Mathlib
import Definitions.hex_34.hex_a8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLifted
import Definitions.hex_13.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtCoord
import Definitions.hex_72.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModPSquaredStalkSurjective
import Definitions.hex_17.hex_5f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_NadelVanishingPairs_NadelVanishingLemmas_ModPSquaredStalkSurjective
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace GlobalTheory GlobalTheory.DI GlobalTheory.LogDR GlobalTheory.LogPair GlobalTheory.Cartier ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor

theorem GlobalTheory.T.mod_p_squared_stalk_surjective : ∀ (p : ℕ) [Fact p.Prime] (Y X : Scheme.{0}) (g : Y ⟶ Sp (ZMod (p ^ 2))) (f : X ⟶ Sp (ZMod p)) (π : X ⟶ Y), IsPullback π f g (spMap (ZMod.castHom (dvd_pow_self p two_ne_zero) (ZMod p))) → ∀ y : X, Function.Surjective (π.stalkMap y).hom ∧ ∀ z, (π.stalkMap y).hom z = 0 ↔ ∃ w, z = p * w := by sorry
