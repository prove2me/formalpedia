-- Prove2me | Theorems.hex_56.hex_ff.Thm_CriticalSparseQ2_int_mul4_swap
-- name    : CriticalSparseQ2.int_mul4_swap
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T15:27:02.482878+00:00
-- url     : https://prove2.me/theorems/56ff30a8-6d8d-5d4c-bc23-362e1f9838e6
-- title:
--   Int mul4 swap (ARR-2026-35FG77E8VH8PXTTR)
-- statement:
--   Formalized theorem `CriticalSparseQ2.int_mul4_swap` from **Complete Characterization of Two Distinct Eigenvalues at the Critical Sparse-Complement Boundary e(Gbar) = n - 2 via Faithful Chord Lifts and Closed-Form Spectral Drops** (`ARR-2026-35FG77E8VH8PXTTR`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/CriticalSparseQ2Core.lean` (`ARR-2026-35FG77E8VH8PXTTR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Characterization of Two Distinct Eigenvalues at the Critical Sparse-Complement Boundary e(Gbar) = n - 2 via Faithful Chord Lifts and Closed-Form Spectr", AIRR.SCIENCE record ARR-2026-35FG77E8VH8PXTTR, https://airr.science/papers/ARR-2026-35FG77E8VH8PXTTR/ (DOI: 10.5281/zenodo.24731606) â€” src/lean/CriticalSparseQ2Core.lean#L96-L101

import Definitions.hex_46.hex_96.Def_CriticalSparseQ2Core_8PXTTR

open CriticalSparseQ2

theorem CriticalSparseQ2.int_mul4_swap (a b c d : Int) : a * b * (c * d) = a * d * (b * c) := by sorry
