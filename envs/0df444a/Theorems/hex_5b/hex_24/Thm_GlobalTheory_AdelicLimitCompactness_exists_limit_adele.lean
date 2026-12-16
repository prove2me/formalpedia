-- Prove2me | Theorems.hex_5b.hex_24.Thm_GlobalTheory_AdelicLimitCompactness_exists_limit_adele
-- name    : GlobalTheory.AdelicLimitCompactness.exists_limit_adele
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T07:44:42.704133+00:00
-- url     : https://prove2.me/theorems/5b242151-ef6d-5bca-9d26-d2dd1f5c2c1b
-- title:
--   Adelic Limit Compactness: exists limit adele
-- statement:
--   The Adelic Limit Compactness construction uses the exists limit adele property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactSpaceIntegers.lean#L59-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactSpaceIntegers.lean#L59-L72

import Mathlib
import Definitions.hex_60.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDivPlace
import Definitions.hex_1e.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactSpaceIntegers
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open IsDedekindDomain
open scoped TensorProduct
open GlobalTheory.LKTrip GlobalTheory.LKGeo GlobalTheory.UPel.HT
open GlobalTheory GlobalTheory.AdelicLimitCompactness
variable {p : ℕ}

theorem GlobalTheory.AdelicLimitCompactness.exists_limit_adele (c : ℕ → ℤ)
    (hc : ∀ n m : ℕ, 0 < n → 0 < m → Nat.Coprime (n * m) p → ∃ z : ℤ, c (n * m) = c n + n * z) :
    ∃ a : AfP p, ∀ n : ℕ, 0 < n → Nat.Coprime n p → ∃ b : AfP p, IsIntAf b ∧ a = (c n : AfP p) + n * b := by sorry
