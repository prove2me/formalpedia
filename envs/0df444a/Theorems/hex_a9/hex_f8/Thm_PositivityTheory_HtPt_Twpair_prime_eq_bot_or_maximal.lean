-- Prove2me | Theorems.hex_a9.hex_f8.Thm_PositivityTheory_HtPt_Twpair_prime_eq_bot_or_maximal
-- name    : PositivityTheory.HtPt.Twpair.prime_eq_bot_or_maximal
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:32:13.908137+00:00
-- url     : https://prove2.me/theorems/a9f8841d-2f9f-5112-83f6-c696460ba4e6
-- title:
--   Twpair: prime eq bot or maximal
-- statement:
--   The Twpair construction uses the prime eq bot or maximal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/TwpairAlg.lean#L160-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/TwpairAlg.lean#L160-L170

import Mathlib
import Definitions.hex_ad.hex_a8.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_IsPolLatticePlane
import Definitions.hex_7d.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderContainsCharacters
import Definitions.hex_f2.hex_16.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwpairAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.HT
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Twpair
variable {C : Type} [Field C] {v : Valuation C NNReal} {O : Type} [CommRing O] [Algebra O C]

theorem PositivityTheory.HtPt.Twpair.prime_eq_bot_or_maximal [IsLocalRing O] (hv : v.Integers O) (P : Ideal O) [hP : P.IsPrime] :
    P = ⊥ ∨ P = IsLocalRing.maximalIdeal O := by sorry
