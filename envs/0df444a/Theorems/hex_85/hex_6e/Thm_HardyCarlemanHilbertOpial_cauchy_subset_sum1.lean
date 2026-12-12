-- Prove2me | Theorems.hex_85.hex_6e.Thm_HardyCarlemanHilbertOpial_cauchy_subset_sum1
-- name    : HardyCarlemanHilbertOpial.cauchy_subset_sum1
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T10:58:21.238478+00:00
-- url     : https://prove2.me/theorems/856e9943-de54-5a02-b773-c962701305df
-- title:
--   Cauchy subset sum1 (ARR-2026-6MNXQW8YX096Q98H)
-- statement:
--   Formalized theorem `HardyCarlemanHilbertOpial.cauchy_subset_sum1` from **Exact Discrete-to-Integral Inequality Geometry: Carleman-Redheffer Pade Refinements, Finite-N Hardy and Copson Dual Deficit Identities, Hilbert Matrix Schur-Midpoint Spectral Envelopes, and Sharp Even/Odd Two-Endpoint Discrete Opial Inequalities** (`ARR-2026-6MNXQW8YX096Q98H`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HardyCarlemanHilbertOpial.lean` (`ARR-2026-6MNXQW8YX096Q98H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Discrete-to-Integral Inequality Geometry: Carleman-Redheffer Pade Refinements, Finite-N Hardy and Copson Dual Deficit Identities, Hilbert Matrix Schur-Mid", AIRR.SCIENCE record ARR-2026-6MNXQW8YX096Q98H, https://airr.science/papers/ARR-2026-6MNXQW8YX096Q98H/ — src/lean/HardyCarlemanHilbertOpial.lean#L1245-L1278

import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial

theorem HardyCarlemanHilbertOpial.cauchy_subset_sum1 (w f : Nat → Int)
    (hw : ∀ k, 1 ≤ k → w k = 0 ∨ w k = 1)
    (hf0 : ∀ k, 1 ≤ k → w k = 0 → f k = 0) :
    ∀ N : Nat, (sum1 f N) ^ 2 ≤ sum1 w N * sum1 (fun k => f k ^ 2) N := by sorry
