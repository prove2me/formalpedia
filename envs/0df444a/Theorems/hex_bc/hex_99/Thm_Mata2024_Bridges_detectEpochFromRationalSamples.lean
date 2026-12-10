-- Prove2me | Theorems.hex_bc.hex_99.Thm_Mata2024_Bridges_detectEpochFromRationalSamples
-- name    : Mata2024.Bridges.detectEpochFromRationalSamples
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T17:30:43.433484+00:00
-- url     : https://prove2.me/theorems/bc997abe-d61a-5264-8a6a-15b7d7c3249d
-- title:
--   Detect a regime epoch from finitely many rational samples
-- statement:
--   The nth epoch has occurred exactly when a countable search finds n successive distinct observed states.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open Set
open scoped NNReal
set_option autoImplicit false

theorem Mata2024.Bridges.detectEpochFromRationalSamples {E : Type} (τ : ℕ → ℝ≥0) (hτ : StrictMono τ)
    (N : ℝ≥0 → ℕ) (hN : ∀ t j, N t = j ↔ τ j ≤ t ∧ t < τ (j+1))
    (J : ℕ → E) (hJ : ∀ j, J (j+1) ≠ J j)
    (n : ℕ) (t : ℝ≥0) :
    let Q (r : ℚ) := min t (Real.toNNReal (r : ℝ))
    τ n ≤ t ↔ ∃ z : Fin (n+1) → ℚ,
      Monotone (fun k => Q (z k)) ∧ ∀ k : Fin n,
        J (N (Q (z k.castSucc))) ≠ J (N (Q (z k.succ))) := by sorry
