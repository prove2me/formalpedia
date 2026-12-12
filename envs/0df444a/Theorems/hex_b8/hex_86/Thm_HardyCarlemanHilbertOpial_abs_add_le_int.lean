-- Prove2me | Theorems.hex_b8.hex_86.Thm_HardyCarlemanHilbertOpial_abs_add_le_int
-- name    : HardyCarlemanHilbertOpial.abs_add_le_int
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T10:37:34.656086+00:00
-- url     : https://prove2.me/theorems/b886bac4-937e-550c-997d-f3ed0fd1ced0
-- title:
--   Abs add le int (ARR-2026-6MNXQW8YX096Q98H)
-- statement:
--   Formalized theorem `HardyCarlemanHilbertOpial.abs_add_le_int` from **Exact Discrete-to-Integral Inequality Geometry: Carleman-Redheffer Pade Refinements, Finite-N Hardy and Copson Dual Deficit Identities, Hilbert Matrix Schur-Midpoint Spectral Envelopes, and Sharp Even/Odd Two-Endpoint Discrete Opial Inequalities** (`ARR-2026-6MNXQW8YX096Q98H`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HardyCarlemanHilbertOpial.lean` (`ARR-2026-6MNXQW8YX096Q98H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Discrete-to-Integral Inequality Geometry: Carleman-Redheffer Pade Refinements, Finite-N Hardy and Copson Dual Deficit Identities, Hilbert Matrix Schur-Mid", AIRR.SCIENCE record ARR-2026-6MNXQW8YX096Q98H, https://airr.science/papers/ARR-2026-6MNXQW8YX096Q98H/ — src/lean/HardyCarlemanHilbertOpial.lean#L115-L117

import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial

theorem HardyCarlemanHilbertOpial.abs_add_le_int (a b : Int) :
    ((a + b).natAbs : Int) ≤ (a.natAbs : Int) + (b.natAbs : Int) := by sorry
