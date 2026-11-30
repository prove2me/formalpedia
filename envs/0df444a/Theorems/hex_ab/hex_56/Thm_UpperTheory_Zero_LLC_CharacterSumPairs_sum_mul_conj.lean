-- Prove2me | Theorems.hex_ab.hex_56.Thm_UpperTheory_Zero_LLC_CharacterSumPairs_sum_mul_conj
-- name    : UpperTheory.Zero.LLC.CharacterSumPairs.sum_mul_conj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:22:30.375656+00:00
-- url     : https://prove2.me/theorems/ab5610b9-773a-51c3-9171-32811fb095e6
-- title:
--   Character Sum Pairs: sum mul conj
-- statement:
--   The Character Sum Pairs construction uses the sum mul conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/LocalLanglands/LocalCentralUnits/PinChar.lean#L22-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/LocalLanglands/LocalCentralUnits/PinChar.lean#L22-L31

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

theorem UpperTheory.Zero.LLC.CharacterSumPairs.sum_mul_conj (χ ψ : G →* ℂˣ) :
    ∑ z, ((χ z : ℂˣ) : ℂ) * conj ((ψ z : ℂˣ) : ℂ) = if χ = ψ then (Fintype.card G : ℂ) else 0 := by sorry
