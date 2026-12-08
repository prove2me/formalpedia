-- Prove2me | Theorems.hex_80.hex_a1.Thm_HirschMoveCore_pow2_add
-- name    : HirschMoveCore.pow2_add
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T06:19:52.405508+00:00
-- url     : https://prove2.me/theorems/80a1dbee-981c-5e52-8823-742339a01b1c
-- title:
--   Pow2 add (ARR-2026-5T648K7WRG9EYT22)
-- statement:
--   Formalized theorem `HirschMoveCore.pow2_add` from **Exact-Q Polytope-Diameter Certificates, Projective Doubly-Stochastic Packing Isomorphisms, and Machine-Checked s-Move Lower Bounds for the Disproof of the Polynomial Hirsch Conjecture** (`ARR-2026-5T648K7WRG9EYT22`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/HirschMoveCore.lean` (`ARR-2026-5T648K7WRG9EYT22`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact-Q Polytope-Diameter Certificates, Projective Doubly-Stochastic Packing Isomorphisms, and Machine-Checked s-Move Lower Bounds for the Disproof of the Polyn", AIRR.SCIENCE record ARR-2026-5T648K7WRG9EYT22, https://airr.science/papers/ARR-2026-5T648K7WRG9EYT22/ (DOI: 10.5281/zenodo.24645606) â€” lean/HirschMoveCore.lean#L69-L76

import Definitions.hex_3d.hex_8a.Def_HirschMoveCore_9EYT22

open HirschMoveCore

theorem HirschMoveCore.pow2_add (a b : Nat) : pow2 (a + b) = pow2 a * pow2 b := by sorry
