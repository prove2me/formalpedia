-- Prove2me | Theorems.hex_76.hex_51.Thm_FreeProbCore_catalan_pos_and_table
-- name    : FreeProbCore.catalan_pos_and_table
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T21:56:07.810129+00:00
-- url     : https://prove2.me/theorems/76516c6f-6475-53c8-8ee3-d54d8f2bf28d
-- title:
--   Catalan pos and table: Theorem 1 (Universal Inductive Catalan Positivity & Exact Early Semicircle Moments):
-- statement:
--   Theorem 1 (Universal Inductive Catalan Positivity & Exact Early Semicircle Moments):
--       For EVERY n : Nat, catalan n >= 1, and (C_0, C_1, C_2, C_3, C_4) = (1, 1, 2, 5, 14)!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FreeProbCore.catalan_pos_and_table` from `lean/FreeProbCore.lean` (`ARR-2026-7B10MGCZ808B4TNQ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Machine-Checked Exact-Rational Free-Probability Certificates for Sparse Random Hamiltonians, Non-Crossing Cumulant Bijections, and Spiked Spectral Phase Transit", AIRR.SCIENCE record ARR-2026-7B10MGCZ808B4TNQ, https://airr.science/papers/ARR-2026-7B10MGCZ808B4TNQ/ (DOI: 10.5281/zenodo.24646473) â€” lean/FreeProbCore.lean#L26-L49

import Definitions.hex_84.hex_79.Def_FreeProbCore_8B4TNQ

open FreeProbCore

theorem FreeProbCore.catalan_pos_and_table (n : Nat) :
    1 ≤ catalan n ∧
    (catalan 0 = 1 ∧ catalan 1 = 1 ∧ catalan 2 = 2 ∧ catalan 3 = 5 ∧ catalan 4 = 14) := by sorry
