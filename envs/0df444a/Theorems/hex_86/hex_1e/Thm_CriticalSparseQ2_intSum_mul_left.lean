-- Prove2me | Theorems.hex_86.hex_1e.Thm_CriticalSparseQ2_intSum_mul_left
-- name    : CriticalSparseQ2.intSum_mul_left
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T15:26:46.203412+00:00
-- url     : https://prove2.me/theorems/861efc5b-d0bd-5cf3-a9fc-a2e155b04ab1
-- title:
--   Int Sum mul left (ARR-2026-35FG77E8VH8PXTTR)
-- statement:
--   Formalized theorem `CriticalSparseQ2.intSum_mul_left` from **Complete Characterization of Two Distinct Eigenvalues at the Critical Sparse-Complement Boundary e(Gbar) = n - 2 via Faithful Chord Lifts and Closed-Form Spectral Drops** (`ARR-2026-35FG77E8VH8PXTTR`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/CriticalSparseQ2Core.lean` (`ARR-2026-35FG77E8VH8PXTTR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Characterization of Two Distinct Eigenvalues at the Critical Sparse-Complement Boundary e(Gbar) = n - 2 via Faithful Chord Lifts and Closed-Form Spectr", AIRR.SCIENCE record ARR-2026-35FG77E8VH8PXTTR, https://airr.science/papers/ARR-2026-35FG77E8VH8PXTTR/ (DOI: 10.5281/zenodo.24731606) â€” src/lean/CriticalSparseQ2Core.lean#L56-L61

import Definitions.hex_46.hex_96.Def_CriticalSparseQ2Core_8PXTTR

open CriticalSparseQ2

theorem CriticalSparseQ2.intSum_mul_left : ∀ (m : Nat) (c : Int) (f : Nat → Int),
    intSum m (fun k => c * f k) = c * intSum m f := by sorry
