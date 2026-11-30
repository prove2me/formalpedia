-- Prove2me | Theorems.hex_5b.hex_42.Thm_GlobalTheory_LocPlace_norm_natCast_prime_lt_one
-- name    : GlobalTheory.LocPlace.norm_natCast_prime_lt_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T22:10:19.259117+00:00
-- url     : https://prove2.me/theorems/5b42a4c5-515f-5b00-b33d-3f2e654976a9
-- title:
--   Loc Place: norm nat Cast prime lt one
-- statement:
--   The Loc Place construction uses the norm nat Cast prime lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsPlaceOverPrimeOfPadicAlgClEmbedding.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsPlaceOverPrimeOfPadicAlgClEmbedding.lean#L22-L25

import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_41.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPlaceOverPrimeOfPadicAlgClEmbedding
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
noncomputable section
open GlobalTheory GlobalTheory.LocPlace

theorem GlobalTheory.LocPlace.norm_natCast_prime_lt_one (l : ℕ) [Fact l.Prime] : ‖((l : ℕ) : PadicAlgCl l)‖ < 1 := by sorry
