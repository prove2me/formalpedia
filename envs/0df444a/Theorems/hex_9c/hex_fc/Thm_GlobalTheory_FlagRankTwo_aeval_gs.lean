-- Prove2me | Theorems.hex_9c.hex_fc.Thm_GlobalTheory_FlagRankTwo_aeval_gs
-- name    : GlobalTheory.FlagRankTwo.aeval_gs
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:08:41.150844+00:00
-- url     : https://prove2.me/theorems/9cfcdac1-73d5-5a77-b527-0a68ab92bda6
-- title:
--   Flag Rank Two: aeval gs
-- statement:
--   The Flag Rank Two construction uses the aeval gs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagPairChernExchangeIdentity.lean#L91-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagPairChernExchangeIdentity.lean#L91-L93

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_68.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BracketIndepOfCofactors
import Definitions.hex_16.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPairChernExchangeIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Finset Formalism.BasicNotions Formalism.BasicNotions.DV
open GlobalTheory GlobalTheory.FlagRankTwo

theorem GlobalTheory.FlagRankTwo.aeval_gs {n : ℕ} {S : Type*} [CommRing S] (f : Fin n → S) (k : ℕ) (x y : MvPolynomial (Fin n) S) :
    aeval f (gs k x y) = gs k (aeval f x) (aeval f y) := by sorry
