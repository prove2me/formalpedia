-- Prove2me | Theorems.hex_80.hex_25.Thm_GlobalTheory_localizedModule_map_injective_of_surjective_of_rankAtStalk
-- name    : GlobalTheory.localizedModule_map_injective_of_surjective_of_rankAtStalk
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:33:14.755062+00:00
-- url     : https://prove2.me/theorems/8025f9d9-592c-541e-bc63-3d7fe842b794
-- title:
--   Global Theory: localized Module map injective of surjective of rank At Stalk
-- statement:
--   The Global Theory construction uses the localized Module map injective of surjective of rank At Stalk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEmbeddingBijectiveLocalizedModuleMapOfRank.lean#L7-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEmbeddingBijectiveLocalizedModuleMapOfRank.lean#L7-L26

import Mathlib
import Definitions.hex_6e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEmbeddingBijectiveLocalizedModuleMapOfRank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Module

theorem GlobalTheory.localizedModule_map_injective_of_surjective_of_rankAtStalk
    {R Q : Type} [CommRing R] [AddCommGroup Q] [Module R Q] [Module.Finite R Q] [Module.Flat R Q]
    (r : ℕ) (P : PrimeSpectrum R) (hP : Module.rankAtStalk Q P = r) (φ : (Fin r → R) →ₗ[R] Q)
    (hs : Function.Surjective (LocalizedModule.map P.asIdeal.primeCompl φ)) :
    Function.Injective (LocalizedModule.map P.asIdeal.primeCompl φ) := by sorry
