-- Prove2me | Theorems.hex_91.hex_43.Thm_UpperTheory_Zero_LLC_CharacterSumPairs_pow_of_deg
-- name    : UpperTheory.Zero.LLC.CharacterSumPairs.pow_of_deg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:23:23.229287+00:00
-- url     : https://prove2.me/theorems/9143a9fd-49ed-49c5-8506-543e9f1cabf4
-- title:
--   Character Sum Pairs: pow of deg
-- statement:
--   The Character Sum Pairs construction uses the pow of deg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/LocalLanglands/LocalCentralUnits/PinFld.lean#L54-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/LocalLanglands/LocalCentralUnits/PinFld.lean#L54-L79

import Mathlib
import Definitions.hex_af.hex_3f.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_LocalCentralUnits_PinChar
import Definitions.hex_bb.hex_54.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_LocalCentralUnits_PinNum
import Definitions.hex_38.hex_78.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_LocalCentralUnits_PinFld
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset
open UpperTheory UpperTheory.Zero UpperTheory.Zero.LLC UpperTheory.Zero.LLC.CharacterSumPairs
variable {g : ℕ} [Fact g.Prime] {n : ℕ} {K : Type} [Field K] [Algebra (ZMod g) K]

theorem UpperTheory.Zero.LLC.CharacterSumPairs.pow_of_deg (hn : 0 < n) (hr : Module.finrank (ZMod g) K = n) (z : K)
    (hd : (minpoly (ZMod g) z).natDegree ≠ n) : ∃ p ∈ n.primeFactors, z ^ g ^ (n / p) = z := by sorry
