-- Prove2me | Theorems.hex_8e.hex_04.Thm_HirschMoveCore_npow_pow2
-- name    : HirschMoveCore.npow_pow2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T06:20:16.764263+00:00
-- url     : https://prove2.me/theorems/8e041a9d-b08a-5f49-8408-e30f3b1b0b57
-- title:
--   Npow pow2 (ARR-2026-5T648K7WRG9EYT22)
-- statement:
--   Formalized theorem `HirschMoveCore.npow_pow2` from **Exact-Q Polytope-Diameter Certificates, Projective Doubly-Stochastic Packing Isomorphisms, and Machine-Checked s-Move Lower Bounds for the Disproof of the Polynomial Hirsch Conjecture** (`ARR-2026-5T648K7WRG9EYT22`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/HirschMoveCore.lean` (`ARR-2026-5T648K7WRG9EYT22`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact-Q Polytope-Diameter Certificates, Projective Doubly-Stochastic Packing Isomorphisms, and Machine-Checked s-Move Lower Bounds for the Disproof of the Polyn", AIRR.SCIENCE record ARR-2026-5T648K7WRG9EYT22, https://airr.science/papers/ARR-2026-5T648K7WRG9EYT22/ (DOI: 10.5281/zenodo.24645606) â€” lean/HirschMoveCore.lean#L82-L87

import Definitions.hex_3d.hex_8a.Def_HirschMoveCore_9EYT22

open HirschMoveCore

theorem HirschMoveCore.npow_pow2 (r k : Nat) : npow (pow2 r) k = pow2 (r * k) := by sorry
