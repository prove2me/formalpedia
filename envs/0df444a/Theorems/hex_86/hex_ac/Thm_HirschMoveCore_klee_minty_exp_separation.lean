-- Prove2me | Theorems.hex_86.hex_ac.Thm_HirschMoveCore_klee_minty_exp_separation
-- name    : HirschMoveCore.klee_minty_exp_separation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T06:20:01.583859+00:00
-- url     : https://prove2.me/theorems/86ac65df-e751-5fa5-8d6f-7882f0d433b1
-- title:
--   Klee minty exp separation: Theorem 3 (Universal Klee-Minty Exponential Pivot Separation):
-- statement:
--   Theorem 3 (Universal Klee-Minty Exponential Pivot Separation):
--       For EVERY dimension d >= 2, d < 2^d - 1 (equivalently d + 1 < 2^d)!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `HirschMoveCore.klee_minty_exp_separation` from `lean/HirschMoveCore.lean` (`ARR-2026-5T648K7WRG9EYT22`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact-Q Polytope-Diameter Certificates, Projective Doubly-Stochastic Packing Isomorphisms, and Machine-Checked s-Move Lower Bounds for the Disproof of the Polyn", AIRR.SCIENCE record ARR-2026-5T648K7WRG9EYT22, https://airr.science/papers/ARR-2026-5T648K7WRG9EYT22/ (DOI: 10.5281/zenodo.24645606) â€” lean/HirschMoveCore.lean#L89-L104

import Definitions.hex_3d.hex_8a.Def_HirschMoveCore_9EYT22

open HirschMoveCore

theorem HirschMoveCore.klee_minty_exp_separation (d : Nat) (hd : 2 ≤ d) :
    d + 1 < pow2 d := by sorry
