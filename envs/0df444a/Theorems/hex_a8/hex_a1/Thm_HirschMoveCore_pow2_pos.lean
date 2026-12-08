-- Prove2me | Theorems.hex_a8.hex_a1.Thm_HirschMoveCore_pow2_pos
-- name    : HirschMoveCore.pow2_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T06:19:41.442997+00:00
-- url     : https://prove2.me/theorems/a8a11af1-020b-5774-aab9-3505d2bfa5ee
-- title:
--   Pow2 pos (ARR-2026-5T648K7WRG9EYT22)
-- statement:
--   Formalized theorem `HirschMoveCore.pow2_pos` from **Exact-Q Polytope-Diameter Certificates, Projective Doubly-Stochastic Packing Isomorphisms, and Machine-Checked s-Move Lower Bounds for the Disproof of the Polynomial Hirsch Conjecture** (`ARR-2026-5T648K7WRG9EYT22`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/HirschMoveCore.lean` (`ARR-2026-5T648K7WRG9EYT22`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact-Q Polytope-Diameter Certificates, Projective Doubly-Stochastic Packing Isomorphisms, and Machine-Checked s-Move Lower Bounds for the Disproof of the Polyn", AIRR.SCIENCE record ARR-2026-5T648K7WRG9EYT22, https://airr.science/papers/ARR-2026-5T648K7WRG9EYT22/ (DOI: 10.5281/zenodo.24645606) â€” lean/HirschMoveCore.lean#L53-L56

import Definitions.hex_3d.hex_8a.Def_HirschMoveCore_9EYT22

open HirschMoveCore

theorem HirschMoveCore.pow2_pos (n : Nat) : 1 ≤ pow2 n := by sorry
