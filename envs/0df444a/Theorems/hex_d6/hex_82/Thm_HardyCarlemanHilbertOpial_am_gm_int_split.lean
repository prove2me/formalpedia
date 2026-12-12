-- Prove2me | Theorems.hex_d6.hex_82.Thm_HardyCarlemanHilbertOpial_am_gm_int_split
-- name    : HardyCarlemanHilbertOpial.am_gm_int_split
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T11:00:18.692573+00:00
-- url     : https://prove2.me/theorems/d68249e2-d301-5d84-af9b-b0b2a756a2a5
-- title:
--   Am gm int split (ARR-2026-6MNXQW8YX096Q98H)
-- statement:
--   Formalized theorem `HardyCarlemanHilbertOpial.am_gm_int_split` from **Exact Discrete-to-Integral Inequality Geometry: Carleman-Redheffer Pade Refinements, Finite-N Hardy and Copson Dual Deficit Identities, Hilbert Matrix Schur-Midpoint Spectral Envelopes, and Sharp Even/Odd Two-Endpoint Discrete Opial Inequalities** (`ARR-2026-6MNXQW8YX096Q98H`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/HardyCarlemanHilbertOpial.lean` (`ARR-2026-6MNXQW8YX096Q98H`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Discrete-to-Integral Inequality Geometry: Carleman-Redheffer Pade Refinements, Finite-N Hardy and Copson Dual Deficit Identities, Hilbert Matrix Schur-Mid", AIRR.SCIENCE record ARR-2026-6MNXQW8YX096Q98H, https://airr.science/papers/ARR-2026-6MNXQW8YX096Q98H/ — src/lean/HardyCarlemanHilbertOpial.lean#L1367-L1384

import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial

theorem HardyCarlemanHilbertOpial.am_gm_int_split (a b N : Int) (hsum : a + b = N) :
    4 * a * b ≤ if N % 2 = 0 then N ^ 2 else N ^ 2 - 1 := by sorry
