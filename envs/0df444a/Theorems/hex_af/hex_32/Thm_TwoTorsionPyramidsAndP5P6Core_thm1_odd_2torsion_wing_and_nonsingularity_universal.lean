-- Prove2me | Theorems.hex_af.hex_32.Thm_TwoTorsionPyramidsAndP5P6Core_thm1_odd_2torsion_wing_and_nonsingularity_universal
-- name    : TwoTorsionPyramidsAndP5P6Core.thm1_odd_2torsion_wing_and_nonsingularity_universal
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T03:55:12.864269+00:00
-- url     : https://prove2.me/theorems/af32922d-b049-5076-9dca-ef85ffe2550c
-- title:
--   Thm1 odd 2torsion wing and nonsingularity universal: Theorem 1: Universal arithmetic core of the width-(2g - 1) odd-k 2-torsion pyramid
-- statement:
--   Theorem 1: Universal arithmetic core of the width-(2g - 1) odd-k 2-torsion pyramid.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `TwoTorsionPyramidsAndP5P6Core.thm1_odd_2torsion_wing_and_nonsingularity_universal` from `src/lean/TwoTorsionPyramidsAndP5P6Core.lean` (`ARR-2026-771SF3VWNH8WSTV9`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Odd-k Nonsingular 2-Elementary Torsion Pyramids and Complete Closed-Form Integral Smith Normal Forms of D(P_n^5) and D(P_n^6)", AIRR.SCIENCE record ARR-2026-771SF3VWNH8WSTV9, https://airr.science/papers/ARR-2026-771SF3VWNH8WSTV9/ â€” src/lean/TwoTorsionPyramidsAndP5P6Core.lean#L98-L139

import Definitions.hex_6e.hex_9b.Def_TwoTorsionPyramidsAndP5P6Core_8WSTV9

open TwoTorsionPyramidsAndP5P6Core

theorem TwoTorsionPyramidsAndP5P6Core.thm1_odd_2torsion_wing_and_nonsingularity_universal
    (q g : Nat) (c : Int) (hg_dvd : g ∣ (q + 1)) :
    (c + (2 - c) = 2) ∧
    (((q + 1) % 2 = 0 ∨ (∃ k : Int, c = 2 * k)) →
      (∃ m1 : Int, wMinus q c = 2 * m1 + 1) ∧
      (∃ m2 : Int, wPlus q c = 2 * m2 + 1)) ∧
    (∀ d : Nat, 1 ≤ d → d < g →
      lambdaPos q c d ≠ 0 ∧ lambdaNeg q c d ≠ 0) ∧
    (∀ d : Nat,
      lambdaPos q 1 d = ((d + 1 : Nat) : Int) * ((q + 1 : Nat) : Int) + (d : Int) ∧
      lambdaNeg q 1 d = ((d + 1 : Nat) : Int) * ((q + 1 : Nat) : Int) - (d : Int)) := by sorry
