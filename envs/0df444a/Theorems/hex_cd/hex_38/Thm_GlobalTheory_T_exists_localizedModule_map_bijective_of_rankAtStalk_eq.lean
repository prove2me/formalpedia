-- Prove2me | Theorems.hex_cd.hex_38.Thm_GlobalTheory_T_exists_localizedModule_map_bijective_of_rankAtStalk_eq
-- name    : GlobalTheory.T.exists_localizedModule_map_bijective_of_rankAtStalk_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T13:12:21.385245+00:00
-- url     : https://prove2.me/theorems/cd383cde-905d-4bb9-8849-8502608e3710
-- title:
--   T: exists localized Module map bijective of rank At Stalk eq
-- statement:
--   The T construction uses the exists localized Module map bijective of rank At Stalk eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEmbeddingBijectiveLocalizedModuleMapOfRankStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEmbeddingBijectiveLocalizedModuleMapOfRankStatement.lean#L5-L6

import Mathlib
import Definitions.hex_6e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEmbeddingBijectiveLocalizedModuleMapOfRank
import Definitions.hex_7c.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEmbeddingBijectiveLocalizedModuleMapOfRankStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_localizedModule_map_bijective_of_rankAtStalk_eq : ∀ (R Q : Type) [CommRing R] [AddCommGroup Q] [Module R Q] [Module.Finite R Q] [Module.Flat R Q] (N r : ℕ) (b : Fin N → Q), Submodule.span R (Set.range b) = ⊤ → (∀ P : PrimeSpectrum R, Module.rankAtStalk Q P = r) → ∀ P₀ : PrimeSpectrum R, ∃ (σ : Fin r ↪ Fin N) (f : R), f ∉ P₀.asIdeal ∧ Function.Bijective (LocalizedModule.map (Submonoid.powers f) (Fintype.linearCombination R (b ∘ σ))) := by sorry
