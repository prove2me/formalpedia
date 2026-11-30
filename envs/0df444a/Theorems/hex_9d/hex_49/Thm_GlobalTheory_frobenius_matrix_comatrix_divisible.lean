-- Prove2me | Theorems.hex_9d.hex_49.Thm_GlobalTheory_frobenius_matrix_comatrix_divisible
-- name    : GlobalTheory.frobenius_matrix_comatrix_divisible
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T12:26:43.571629+00:00
-- url     : https://prove2.me/theorems/9d494e10-2593-4aa5-bbd4-8aa3eeaf5a67
-- title:
--   Global Theory: frobenius matrix comatrix divisible
-- statement:
--   The Global Theory construction uses the frobenius matrix comatrix divisible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusMatrixComatrixDivisible.lean#L6-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FrobeniusMatrixComatrixDivisible.lean#L6-L73

import Mathlib
import Definitions.hex_98.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusMatrixComatrixDivisible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory

theorem GlobalTheory.frobenius_matrix_comatrix_divisible {R : Type} [CommRing R] [IsDomain R] (d N N₀ q : ℕ) (p : Fin d → ℕ) (ξ : R)
    (A A' B B' c c' V₀ V₀' : Matrix (Fin d) (Fin d) R) (hξ : ξ ≠ 0) (hB : B * B' = 1) (hc : c * c' = 1)
    (hV : V₀ * V₀' = 1) (hA : A * A' = ξ ^ (2 * N) • (1 : Matrix (Fin d) (Fin d) R))
    (hid : ξ ^ q • (A * B * c) = ξ ^ N • (V₀ * Matrix.diagonal (fun j => ξ ^ p j)))
    (hN : N₀ ≤ N) (hp : ∀ i, |(p i : ℤ) - q| ≤ N₀) :
    (∀ i j, ξ ^ (N - N₀) ∣ A i j) ∧ ∀ i j, ξ ^ (N - N₀) ∣ A' i j := by sorry
