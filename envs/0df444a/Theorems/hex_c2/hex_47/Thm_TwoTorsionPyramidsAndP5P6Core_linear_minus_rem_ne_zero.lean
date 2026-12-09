-- Prove2me | Theorems.hex_c2.hex_47.Thm_TwoTorsionPyramidsAndP5P6Core_linear_minus_rem_ne_zero
-- name    : TwoTorsionPyramidsAndP5P6Core.linear_minus_rem_ne_zero
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T03:54:33.811304+00:00
-- url     : https://prove2.me/theorems/c2477620-7dc1-5960-9fda-2524d907b947
-- title:
--   Linear minus rem ne zero: Helper: if a * M - r = 0 with 1 <= r < M then contradiction (strictly constructive)
-- statement:
--   Helper: if a * M - r = 0 with 1 <= r < M then contradiction (strictly constructive).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TwoTorsionPyramidsAndP5P6Core.linear_minus_rem_ne_zero` from `src/lean/TwoTorsionPyramidsAndP5P6Core.lean` (`ARR-2026-771SF3VWNH8WSTV9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Odd-k Nonsingular 2-Elementary Torsion Pyramids and Complete Closed-Form Integral Smith Normal Forms of D(P_n^5) and D(P_n^6)", AIRR.SCIENCE record ARR-2026-771SF3VWNH8WSTV9, https://airr.science/papers/ARR-2026-771SF3VWNH8WSTV9/ â€” src/lean/TwoTorsionPyramidsAndP5P6Core.lean#L74-L96

import Definitions.hex_6e.hex_9b.Def_TwoTorsionPyramidsAndP5P6Core_8WSTV9

open TwoTorsionPyramidsAndP5P6Core

theorem TwoTorsionPyramidsAndP5P6Core.linear_minus_rem_ne_zero (a : Int) (M r : Nat) (hr1 : 1 ≤ r) (hrM : r < M) :
    a * (M : Int) - (r : Int) ≠ 0 := by sorry
