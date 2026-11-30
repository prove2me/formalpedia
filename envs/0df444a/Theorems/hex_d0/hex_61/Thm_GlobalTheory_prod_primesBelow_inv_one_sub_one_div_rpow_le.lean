-- Prove2me | Theorems.hex_d0.hex_61.Thm_GlobalTheory_prod_primesBelow_inv_one_sub_one_div_rpow_le
-- name    : GlobalTheory.prod_primesBelow_inv_one_sub_one_div_rpow_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:34:49.907545+00:00
-- url     : https://prove2.me/theorems/d0614e54-1bbc-4395-b3dc-48081b153e7a
-- title:
--   Global Theory: prod primes Below inv one sub one div rpow le
-- statement:
--   The Global Theory construction uses the prod primes Below inv one sub one div rpow le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ProdPrimesBelowInvOneSubOneDivRpowLe.lean#L61-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ProdPrimesBelowInvOneSubOneDivRpowLe.lean#L61-L84

import Mathlib
import Definitions.hex_fc.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProdPrimesBelowInvOneSubOneDivRpowLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory

theorem GlobalTheory.prod_primesBelow_inv_one_sub_one_div_rpow_le :
    ∀ (s : ℝ), 0 < s → ∀ N : ℕ, ∏ p ∈ N.primesBelow, (1 - 1 / (p : ℝ) ^ (1 + s))⁻¹ ≤ 1 + 1 / s := by sorry
