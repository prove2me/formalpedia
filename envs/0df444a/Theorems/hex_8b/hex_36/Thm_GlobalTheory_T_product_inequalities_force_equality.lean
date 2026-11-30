-- Prove2me | Theorems.hex_8b.hex_36.Thm_GlobalTheory_T_product_inequalities_force_equality
-- name    : GlobalTheory.T.product_inequalities_force_equality
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:33:20.801254+00:00
-- url     : https://prove2.me/theorems/8b36c8b5-d411-42f5-b256-84300248393a
-- title:
--   T: product inequalities force equality
-- statement:
--   The T construction uses the product inequalities force equality property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ProductInequalitiesForceEqualityStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/ProductInequalitiesForceEqualityStatement.lean#L6-L7

import Mathlib
import Definitions.hex_7a.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProductInequalitiesForceEquality
import Definitions.hex_18.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ProductInequalitiesForceEqualityStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix TensorProduct
open Matrix
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.product_inequalities_force_equality : ∀ (T S : Type) [Fintype T] [Fintype S] (a b : ℕ), 0 < a → 0 < b → ∀ (x D d : T → S → NNReal) (r : S → NNReal) (cA cN cO : NNReal), cN ≠ 0 → (∀ t s, x t s ≤ D t s) → ∏ t, ∏ s, D t s = cA → (∏ t, ∏ s, x t s) ^ (a * b) = cN ^ 2 → cA ^ (a * b) = cN ^ 2 → (∀ s, ∏ t, d t s ≤ r s) → ∏ s, r s = cO → ∏ t, ∏ s, d t s = (∏ t, ∏ s, x t s) ^ b → cO ^ a = cN ^ 2 → (∀ t s, D t s = x t s) ∧ ∀ s, ∏ t, d t s = r s := by sorry
