-- Prove2me | Theorems.hex_7c.hex_13.Thm_CriticalSparseQ2_lemma_2_3_chord_lift_zero
-- name    : CriticalSparseQ2.lemma_2_3_chord_lift_zero
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T15:28:47.518202+00:00
-- url     : https://prove2.me/theorems/7c132bfb-d205-5cda-b0dd-006297af2b26
-- title:
--   Lemma 2 3 chord lift zero: **Lemma 2.3(a):** Adding chord `ab` in coordinate `d` annihilates `⟨ũ_a, ũ_b⟩`
-- statement:
--   **Lemma 2.3(a):** Adding chord `ab` in coordinate `d` annihilates `⟨ũ_a, ũ_b⟩`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `CriticalSparseQ2.lemma_2_3_chord_lift_zero` from `src/lean/CriticalSparseQ2Core.lean` (`ARR-2026-35FG77E8VH8PXTTR`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Characterization of Two Distinct Eigenvalues at the Critical Sparse-Complement Boundary e(Gbar) = n - 2 via Faithful Chord Lifts and Closed-Form Spectr", AIRR.SCIENCE record ARR-2026-35FG77E8VH8PXTTR, https://airr.science/papers/ARR-2026-35FG77E8VH8PXTTR/ (DOI: 10.5281/zenodo.24731606) â€” src/lean/CriticalSparseQ2Core.lean#L357-L367

import Definitions.hex_46.hex_96.Def_CriticalSparseQ2Core_8PXTTR

open CriticalSparseQ2

theorem CriticalSparseQ2.lemma_2_3_chord_lift_zero (d a b : Nat) (hab : a ≠ b) (U : Nat → Nat → Int) :
    rowDot (d + 1) (chordLift d a b U) a b = 0 := by sorry
