-- Prove2me | Theorems.hex_9d.hex_14.Thm_GlobalTheory_LocPlace_ballIdeal_ne_bot
-- name    : GlobalTheory.LocPlace.ballIdeal_ne_bot
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T21:59:00.761106+00:00
-- url     : https://prove2.me/theorems/9d14ad1f-916e-4354-94dc-4ed2fc3983db
-- title:
--   Loc Place: ball Ideal ne bot
-- statement:
--   The Loc Place construction uses the ball Ideal ne bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsPlaceOverPrimeOfPadicAlgClEmbedding.lean#L72-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsPlaceOverPrimeOfPadicAlgClEmbedding.lean#L72-L78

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

theorem GlobalTheory.LocPlace.ballIdeal_ne_bot (l : ℕ) [Fact l.Prime] (E : Type) [Field E] [NumberField E]
    (c : E →+* PadicAlgCl l) : ballIdeal l E c ≠ ⊥ := by sorry
