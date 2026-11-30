-- Prove2me | Theorems.hex_d7.hex_14.Thm_GlobalTheory_abel_sum_tail
-- name    : GlobalTheory.abel_sum_tail
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:13:09.542741+00:00
-- url     : https://prove2.me/theorems/d7149bda-0ede-5825-8b25-a0b0fdb37c59
-- title:
--   Global Theory: abel sum tail
-- statement:
--   The Global Theory construction uses the abel sum tail property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightAbelDecomposition.lean#L18-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightAbelDecomposition.lean#L18-L43

import Mathlib
import Definitions.hex_0b.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightAbelDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexOrder Matrix
open GlobalTheory

theorem GlobalTheory.abel_sum_tail (lam x : ℕ → ℝ) (j N : ℕ) (h : j + 1 ≤ N) :
    ∑ i ∈ Finset.Icc (j + 1) N, lam i * x i =
      lam (j + 1) * (∑ l ∈ Finset.Icc (j + 1) N, x l) -
        ∑ i ∈ Finset.Ico (j + 1) N, (lam i - lam (i + 1)) * ∑ l ∈ Finset.Icc (i + 1) N, x l := by sorry
