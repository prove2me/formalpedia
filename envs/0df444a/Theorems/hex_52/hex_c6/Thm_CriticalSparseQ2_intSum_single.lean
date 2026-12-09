-- Prove2me | Theorems.hex_52.hex_c6.Thm_CriticalSparseQ2_intSum_single
-- name    : CriticalSparseQ2.intSum_single
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T15:28:22.207207+00:00
-- url     : https://prove2.me/theorems/52c6adcf-ac01-5585-8478-e439eab8e6ab
-- title:
--   Int Sum single (ARR-2026-35FG77E8VH8PXTTR)
-- statement:
--   Formalized theorem `CriticalSparseQ2.intSum_single` from **Complete Characterization of Two Distinct Eigenvalues at the Critical Sparse-Complement Boundary e(Gbar) = n - 2 via Faithful Chord Lifts and Closed-Form Spectral Drops** (`ARR-2026-35FG77E8VH8PXTTR`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/CriticalSparseQ2Core.lean` (`ARR-2026-35FG77E8VH8PXTTR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Characterization of Two Distinct Eigenvalues at the Critical Sparse-Complement Boundary e(Gbar) = n - 2 via Faithful Chord Lifts and Closed-Form Spectr", AIRR.SCIENCE record ARR-2026-35FG77E8VH8PXTTR, https://airr.science/papers/ARR-2026-35FG77E8VH8PXTTR/ (DOI: 10.5281/zenodo.24731606) â€” src/lean/CriticalSparseQ2Core.lean#L70-L82

import Definitions.hex_46.hex_96.Def_CriticalSparseQ2Core_8PXTTR

open CriticalSparseQ2

theorem CriticalSparseQ2.intSum_single : ∀ (m w : Nat) (f : Nat → Int),
    w < m → (∀ k, k < m → k ≠ w → f k = 0) → intSum m f = f w := by sorry
