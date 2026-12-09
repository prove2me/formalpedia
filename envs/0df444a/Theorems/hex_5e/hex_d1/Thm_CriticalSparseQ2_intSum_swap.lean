-- Prove2me | Theorems.hex_5e.hex_d1.Thm_CriticalSparseQ2_intSum_swap
-- name    : CriticalSparseQ2.intSum_swap
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T15:28:28.673034+00:00
-- url     : https://prove2.me/theorems/5ed1aabf-4846-538c-b907-9320704da024
-- title:
--   Int Sum swap (ARR-2026-35FG77E8VH8PXTTR)
-- statement:
--   Formalized theorem `CriticalSparseQ2.intSum_swap` from **Complete Characterization of Two Distinct Eigenvalues at the Critical Sparse-Complement Boundary e(Gbar) = n - 2 via Faithful Chord Lifts and Closed-Form Spectral Drops** (`ARR-2026-35FG77E8VH8PXTTR`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/CriticalSparseQ2Core.lean` (`ARR-2026-35FG77E8VH8PXTTR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Characterization of Two Distinct Eigenvalues at the Critical Sparse-Complement Boundary e(Gbar) = n - 2 via Faithful Chord Lifts and Closed-Form Spectr", AIRR.SCIENCE record ARR-2026-35FG77E8VH8PXTTR, https://airr.science/papers/ARR-2026-35FG77E8VH8PXTTR/ (DOI: 10.5281/zenodo.24731606) â€” src/lean/CriticalSparseQ2Core.lean#L84-L92

import Definitions.hex_46.hex_96.Def_CriticalSparseQ2Core_8PXTTR

open CriticalSparseQ2

theorem CriticalSparseQ2.intSum_swap : ∀ (m p : Nat) (F : Nat → Nat → Int),
    intSum m (fun i => intSum p (fun j => F i j)) =
    intSum p (fun j => intSum m (fun i => F i j)) := by sorry
