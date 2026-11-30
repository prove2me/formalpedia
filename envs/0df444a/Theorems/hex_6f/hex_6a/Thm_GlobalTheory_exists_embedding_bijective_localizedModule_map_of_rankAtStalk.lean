-- Prove2me | Theorems.hex_6f.hex_6a.Thm_GlobalTheory_exists_embedding_bijective_localizedModule_map_of_rankAtStalk
-- name    : GlobalTheory.exists_embedding_bijective_localizedModule_map_of_rankAtStalk
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:25:16.338632+00:00
-- url     : https://prove2.me/theorems/6f6a2e8a-facb-476e-b14a-53f2550e2004
-- title:
--   Global Theory: exists embedding bijective localized Module map of rank At Stalk
-- statement:
--   The Global Theory construction uses the exists embedding bijective localized Module map of rank At Stalk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEmbeddingBijectiveLocalizedModuleMapOfRank.lean#L100-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEmbeddingBijectiveLocalizedModuleMapOfRank.lean#L100-L167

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

theorem GlobalTheory.exists_embedding_bijective_localizedModule_map_of_rankAtStalk :
    ∀ (R Q : Type) [CommRing R] [AddCommGroup Q] [Module R Q] [Module.Finite R Q] [Module.Flat R Q]
      (N r : ℕ) (b : Fin N → Q), Submodule.span R (Set.range b) = ⊤ →
      (∀ P : PrimeSpectrum R, Module.rankAtStalk Q P = r) → ∀ P₀ : PrimeSpectrum R,
      ∃ (σ : Fin r ↪ Fin N) (f : R), f ∉ P₀.asIdeal ∧
        Function.Bijective (LocalizedModule.map (Submonoid.powers f)
          (Fintype.linearCombination R (b ∘ σ))) := by sorry
