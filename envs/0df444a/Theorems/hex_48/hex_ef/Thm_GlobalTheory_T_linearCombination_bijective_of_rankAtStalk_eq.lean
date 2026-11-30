-- Prove2me | Theorems.hex_48.hex_ef.Thm_GlobalTheory_T_linearCombination_bijective_of_rankAtStalk_eq
-- name    : GlobalTheory.T.linearCombination_bijective_of_rankAtStalk_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:31:22.734844+00:00
-- url     : https://prove2.me/theorems/48eff151-8ac2-4fad-8505-719963a22428
-- title:
--   T: linear Combination bijective of rank At Stalk eq
-- statement:
--   The T construction uses the linear Combination bijective of rank At Stalk eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveLinearCombinationOfRankAtStalkStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveLinearCombinationOfRankAtStalkStatement.lean#L5-L6

import Mathlib
import Definitions.hex_09.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveLinearCombinationOfRankAtStalk
import Mathlib
import Definitions.hex_0d.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveLinearCombinationOfRankAtStalkStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

set_option maxHeartbeats 1000000

theorem GlobalTheory.T.linearCombination_bijective_of_rankAtStalk_eq : ∀ (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Flat R M] (r : ℕ), (∀ p : PrimeSpectrum R, Module.rankAtStalk M p = r) → ∀ s : Fin r → M, Module.support R (M ⧸ Submodule.span R (Set.range s)) = ∅ → Function.Bijective (Fintype.linearCombination R s) := by sorry
