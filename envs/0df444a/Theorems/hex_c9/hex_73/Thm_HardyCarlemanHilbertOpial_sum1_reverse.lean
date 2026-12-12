-- Prove2me | Theorems.hex_c9.hex_73.Thm_HardyCarlemanHilbertOpial_sum1_reverse
-- name    : HardyCarlemanHilbertOpial.sum1_reverse
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T10:59:44.012996+00:00
-- url     : https://prove2.me/theorems/c973bebc-f99a-555e-8c98-c9b4499c2d98
-- title:
--   Sum1 reverse (ARR-2026-6MNXQW8YX096Q98H)
-- statement:
--   Formalized theorem `HardyCarlemanHilbertOpial.sum1_reverse` from **Exact Discrete-to-Integral Inequality Geometry: Carleman-Redheffer Pade Refinements, Finite-N Hardy and Copson Dual Deficit Identities, Hilbert Matrix Schur-Midpoint Spectral Envelopes, and Sharp Even/Odd Two-Endpoint Discrete Opial Inequalities** (`ARR-2026-6MNXQW8YX096Q98H`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HardyCarlemanHilbertOpial.lean` (`ARR-2026-6MNXQW8YX096Q98H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Discrete-to-Integral Inequality Geometry: Carleman-Redheffer Pade Refinements, Finite-N Hardy and Copson Dual Deficit Identities, Hilbert Matrix Schur-Mid", AIRR.SCIENCE record ARR-2026-6MNXQW8YX096Q98H, https://airr.science/papers/ARR-2026-6MNXQW8YX096Q98H/ — src/lean/HardyCarlemanHilbertOpial.lean#L1316-L1330

import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial

theorem HardyCarlemanHilbertOpial.sum1_reverse (f g : Nat → Int) :
    ∀ M : Nat, (∀ k, 1 ≤ k → k ≤ M → g (M + 1 - k) = f k) → sum1 g M = sum1 f M := by sorry
