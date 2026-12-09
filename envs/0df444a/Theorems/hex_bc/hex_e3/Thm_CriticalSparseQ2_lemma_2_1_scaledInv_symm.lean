-- Prove2me | Theorems.hex_bc.hex_e3.Thm_CriticalSparseQ2_lemma_2_1_scaledInv_symm
-- name    : CriticalSparseQ2.lemma_2_1_scaledInv_symm
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T15:28:34.995198+00:00
-- url     : https://prove2.me/theorems/bce3e24d-95c8-5140-b444-653f3c646d94
-- title:
--   Lemma 2 1 scaled Inv symm: **Lemma 2.1(a):** Symmetry of the scaled involution `Q = 2 U U^T - S I_n`
-- statement:
--   **Lemma 2.1(a):** Symmetry of the scaled involution `Q = 2 U U^T - S I_n`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CriticalSparseQ2.lemma_2_1_scaledInv_symm` from `src/lean/CriticalSparseQ2Core.lean` (`ARR-2026-35FG77E8VH8PXTTR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Characterization of Two Distinct Eigenvalues at the Critical Sparse-Complement Boundary e(Gbar) = n - 2 via Faithful Chord Lifts and Closed-Form Spectr", AIRR.SCIENCE record ARR-2026-35FG77E8VH8PXTTR, https://airr.science/papers/ARR-2026-35FG77E8VH8PXTTR/ (DOI: 10.5281/zenodo.24731606) â€” src/lean/CriticalSparseQ2Core.lean#L122-L132

import Definitions.hex_46.hex_96.Def_CriticalSparseQ2Core_8PXTTR

open CriticalSparseQ2

theorem CriticalSparseQ2.lemma_2_1_scaledInv_symm (d : Nat) (S : Int) (U : Nat → Nat → Int) (i j : Nat) :
    scaledInv d S U i j = scaledInv d S U j i := by sorry
