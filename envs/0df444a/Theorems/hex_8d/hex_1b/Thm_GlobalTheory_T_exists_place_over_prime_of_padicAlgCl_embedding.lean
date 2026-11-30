-- Prove2me | Theorems.hex_8d.hex_1b.Thm_GlobalTheory_T_exists_place_over_prime_of_padicAlgCl_embedding
-- name    : GlobalTheory.T.exists_place_over_prime_of_padicAlgCl_embedding
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T23:18:13.608314+00:00
-- url     : https://prove2.me/theorems/8d1b7772-d8af-5f8f-aa6b-6c4df4e7d432
-- title:
--   T: exists place over prime of padic Alg Cl embedding
-- statement:
--   The T construction uses the exists place over prime of padic Alg Cl embedding property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsPlaceOverPrimeOfPadicAlgClEmbeddingStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsPlaceOverPrimeOfPadicAlgClEmbeddingStatement.lean#L9-L10

import Mathlib
import Definitions.hex_41.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlaceOverPrimeOfPadicAlgClEmbedding
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_cc.hex_61.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlaceOverPrimeOfPadicAlgClEmbeddingStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.MainNotions.N
open scoped Pointwise
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_place_over_prime_of_padicAlgCl_embedding : ∀ (l : ℕ) [Fact l.Prime] (E : Type) [Field E] [NumberField E] (c : E →+* PadicAlgCl l), ∃ v : HeightOneSpectrum (𝓞 E), v ∈ placesOver E l ∧ ∀ x : 𝓞 E, x ∈ v.asIdeal ↔ ‖c (x : E)‖ < 1 := by sorry
