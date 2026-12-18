-- Prove2me | Theorems.hex_aa.hex_04.Thm_GlobalTheory_PadicInversePower_natCast_isUnit_padicInt
-- name    : GlobalTheory.PadicInversePower.natCast_isUnit_padicInt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T11:34:07.737482+00:00
-- url     : https://prove2.me/theorems/aa040298-bf50-5462-80d1-06c9ff9062f3
-- title:
--   Padic Inverse Power: nat Cast is Unit padic Int
-- statement:
--   The Padic Inverse Power construction uses the nat Cast is Unit padic Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NatCastIsUnitPadicInt.lean#L8-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NatCastIsUnitPadicInt.lean#L8-L15

import Definitions.hex_54.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ShCocOn
import Definitions.hex_c4.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsLocallyConstantCycMod
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NatCastIsUnitPadicInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PadicInversePower
open Formalism.ConjugateSelfDual

theorem GlobalTheory.PadicInversePower.natCast_isUnit_padicInt (l : ℕ) [Fact (Nat.Prime l)] (n : ℕ) (h : ¬ l ∣ n) : IsUnit (n : ℤ_[l]) := by sorry
