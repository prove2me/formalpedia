-- Prove2me | Theorems.hex_c1.hex_35.Thm_GlobalTheory_T_prod_primesBelow_inv_one_sub_rpow_le
-- name    : GlobalTheory.T.prod_primesBelow_inv_one_sub_rpow_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:33:02.806224+00:00
-- url     : https://prove2.me/theorems/c1357817-71bb-4f07-a128-7a478eb67461
-- title:
--   T: prod primes Below inv one sub rpow le
-- statement:
--   The T construction uses the prod primes Below inv one sub rpow le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ProdPrimesBelowInvOneSubOneDivRpowLeStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ProdPrimesBelowInvOneSubOneDivRpowLeStatement.lean#L5-L6

import Mathlib
import Definitions.hex_fc.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProdPrimesBelowInvOneSubOneDivRpowLe
import Definitions.hex_27.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProdPrimesBelowInvOneSubOneDivRpowLeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.prod_primesBelow_inv_one_sub_rpow_le : ∀ (s : ℝ), 0 < s → ∀ N : ℕ, ∏ p ∈ N.primesBelow, (1 - 1 / (p : ℝ) ^ (1 + s))⁻¹ ≤ 1 + 1 / s := by sorry
