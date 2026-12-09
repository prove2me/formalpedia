-- Prove2me | Theorems.hex_91.hex_0e.Thm_TwoTorsionPyramidsAndP5P6Core_thm3_k6_special_and_sporadic_universal
-- name    : TwoTorsionPyramidsAndP5P6Core.thm3_k6_special_and_sporadic_universal
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T03:54:55.669344+00:00
-- url     : https://prove2.me/theorems/910eea76-6dd2-5972-8107-e4716c5f07ae
-- title:
--   Thm3 k6 special and sporadic universal: Theorem 3: Universal special-residue polynomial identities for D(P_n^6)
-- statement:
--   Theorem 3: Universal special-residue polynomial identities for D(P_n^6).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TwoTorsionPyramidsAndP5P6Core.thm3_k6_special_and_sporadic_universal` from `src/lean/TwoTorsionPyramidsAndP5P6Core.lean` (`ARR-2026-771SF3VWNH8WSTV9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Odd-k Nonsingular 2-Elementary Torsion Pyramids and Complete Closed-Form Integral Smith Normal Forms of D(P_n^5) and D(P_n^6)", AIRR.SCIENCE record ARR-2026-771SF3VWNH8WSTV9, https://airr.science/papers/ARR-2026-771SF3VWNH8WSTV9/ â€” src/lean/TwoTorsionPyramidsAndP5P6Core.lean#L159-L177

import Definitions.hex_6e.hex_9b.Def_TwoTorsionPyramidsAndP5P6Core_8WSTV9

open TwoTorsionPyramidsAndP5P6Core

theorem TwoTorsionPyramidsAndP5P6Core.thm3_k6_special_and_sporadic_universal (t : Nat) :
    -- r = 10: exact 2x2 determinant det([[-1, -2], [t, -1]]) = 2*t + 1
    ((-1 : Int) * (-1 : Int) - (-2 : Int) * (t : Int) = ((2 * t + 1 : Nat) : Int)) ∧
    -- r = 5 and r = 15: exact divisibility of the two non-unit invariant factors
    ((3 * t + 1) ∣ (15 * t + 5) ∧ (3 * t + 2) ∣ (15 * t + 10)) ∧
    -- r = 12: sporadic nullity 5*t^2 + 3*t = 0 <-> t = 0
    (5 * t * t + 3 * t = 0 ↔ t = 0) := by sorry
