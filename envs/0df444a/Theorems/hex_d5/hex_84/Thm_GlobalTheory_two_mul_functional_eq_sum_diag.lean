-- Prove2me | Theorems.hex_d5.hex_84.Thm_GlobalTheory_two_mul_functional_eq_sum_diag
-- name    : GlobalTheory.two_mul_functional_eq_sum_diag
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:49:02.37605+00:00
-- url     : https://prove2.me/theorems/d584c688-9b38-4b6a-b39b-63775e6c0f3c
-- title:
--   Global Theory: two mul functional eq sum diag
-- statement:
--   The Global Theory construction uses the two mul functional eq sum diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SymmetricFormSumOfSquares.lean#L38-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SymmetricFormSumOfSquares.lean#L38-L77

import Mathlib
import Definitions.hex_1a.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SymmetricFormSumOfSquares
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open scoped BigOperators

theorem GlobalTheory.two_mul_functional_eq_sum_diag (X : Type) [AddCommGroup X] [Module.Finite ℤ X]
    (ℓ : LinearMap.BilinForm ℤ X →ₗ[ℤ] ℤ) :
    ∃ (m : ℕ) (y : Fin m → X) (a : Fin m → ℤ), ∀ β : LinearMap.BilinForm ℤ X,
      (∀ u v, β u v = β v u) → 2 * ℓ β = ∑ i, a i * β (y i) (y i) := by sorry
