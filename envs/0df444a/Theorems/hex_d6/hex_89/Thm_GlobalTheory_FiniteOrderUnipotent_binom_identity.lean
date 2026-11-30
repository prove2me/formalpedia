-- Prove2me | Theorems.hex_d6.hex_89.Thm_GlobalTheory_FiniteOrderUnipotent_binom_identity
-- name    : GlobalTheory.FiniteOrderUnipotent.binom_identity
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:32:02.87638+00:00
-- url     : https://prove2.me/theorems/d689b399-26d9-4b45-999b-573da7a58d98
-- title:
--   Finite Order Unipotent: binom identity
-- statement:
--   The Finite Order Unipotent construction uses the binom identity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteOrderUnipotentAutDivisiblePrimaryEqId.lean#L85-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteOrderUnipotentAutDivisiblePrimaryEqId.lean#L85-L105

import Mathlib
import Definitions.hex_7b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOrderUnipotentAutDivisiblePrimaryEqId
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open GlobalTheory.FiniteOrderUnipotent
open Finset
variable {A : Type} [AddCommGroup A]

theorem GlobalTheory.FiniteOrderUnipotent.binom_identity (N : AddMonoid.End A) (h : ℕ) (hp : (h + 2).Prime) :
    (N + 1) ^ (h + 2) = 1 + (h + 2) • N
      + (h + 2) • (N ^ 2 * ∑ m ∈ range h, ((h + 2).choose (m + 2) / (h + 2)) • N ^ m)
      + N ^ (h + 2) := by sorry
