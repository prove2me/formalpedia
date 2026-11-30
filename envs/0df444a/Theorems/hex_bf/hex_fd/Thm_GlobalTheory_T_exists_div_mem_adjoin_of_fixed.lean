-- Prove2me | Theorems.hex_bf.hex_fd.Thm_GlobalTheory_T_exists_div_mem_adjoin_of_fixed
-- name    : GlobalTheory.T.exists_div_mem_adjoin_of_fixed
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:19:19.192573+00:00
-- url     : https://prove2.me/theorems/bffd0f9d-b4a2-567d-8eb4-6f3b1867c654
-- title:
--   T: exists div mem adjoin of fixed
-- statement:
--   The T construction uses the exists div mem adjoin of fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MemAdjoinDivOfFixedStatement.lean#L5-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/MemAdjoinDivOfFixedStatement.lean#L5-L6

import Mathlib
import Definitions.hex_85.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemAdjoinDivOfFixed
import Definitions.hex_95.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemAdjoinDivOfFixedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_div_mem_adjoin_of_fixed : ∀ (R Ω : Type) [CommRing R] [Nontrivial R] [Field Ω] [CharZero Ω] [IsAlgClosed Ω] [Algebra R Ω] [Algebra.IsAlgebraic R Ω], Function.Injective (algebraMap R Ω) → ∀ (S : Set Ω) (x : Ω), (∀ g : Ω ≃ₐ[R] Ω, (∀ s ∈ S, g s = s) → g x = x) → ∃ b ∈ Algebra.adjoin R S, ∃ c ∈ Algebra.adjoin R S, c ≠ 0 ∧ x = b / c := by sorry
