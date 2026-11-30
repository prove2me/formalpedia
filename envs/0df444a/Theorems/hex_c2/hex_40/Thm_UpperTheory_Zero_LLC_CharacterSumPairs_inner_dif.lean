-- Prove2me | Theorems.hex_c2.hex_40.Thm_UpperTheory_Zero_LLC_CharacterSumPairs_inner_dif
-- name    : UpperTheory.Zero.LLC.CharacterSumPairs.inner_dif
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:21:13.615788+00:00
-- url     : https://prove2.me/theorems/c24025bd-3b00-49c4-9e8b-222b3acf6db2
-- title:
--   Character Sum Pairs: inner dif
-- statement:
--   The Character Sum Pairs construction uses the inner dif property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/LocalLanglands/LocalCentralUnits/PinChar.lean#L37-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/LocalLanglands/LocalCentralUnits/PinChar.lean#L37-L50

import Mathlib
import Definitions.hex_db.hex_87.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SumChar
import Definitions.hex_af.hex_3f.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_LocalCentralUnits_PinChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset ComplexConjugate
open UpperTheory UpperTheory.Zero UpperTheory.Zero.LLC UpperTheory.Zero.LLC.CharacterSumPairs
variable {G : Type} [CommGroup G] [Fintype G]
open Classical

theorem UpperTheory.Zero.LLC.CharacterSumPairs.inner_dif (A B : Finset (G →* ℂˣ)) (ψ : G →* ℂˣ) :
    ∑ z, dif A B z * conj ((ψ z : ℂˣ) : ℂ) =
      (Fintype.card G : ℂ) * ((if ψ ∈ A then 1 else 0) - (if ψ ∈ B then 1 else 0)) := by sorry
