-- Prove2me | Theorems.hex_80.hex_e3.Thm_Projective2DesignKyFan_int_sq_nonneg
-- name    : Projective2DesignKyFan.int_sq_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T16:27:39.931434+00:00
-- url     : https://prove2.me/theorems/80e33014-122d-504e-bc84-c02282afe923
-- title:
--   Int sq nonneg (ARR-2026-484Y437PT496ZRHP)
-- statement:
--   Formalized theorem `Projective2DesignKyFan.int_sq_nonneg` from **Universal Higher-k Ky Fan and Hong Eigenvalue Laws over R, C, and H: Projective 2-Design Delsarte-Bessel Proofs, Exact Sharpness on Gerzon ETFs and Zauner SIC-POVMs, and Strict Quantum Separation for Every k >= 2** (`ARR-2026-484Y437PT496ZRHP`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/Projective2DesignKyFanCore.lean` (`ARR-2026-484Y437PT496ZRHP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Higher-k Ky Fan and Hong Eigenvalue Laws over R, C, and H: Projective 2-Design Delsarte-Bessel Proofs, Exact Sharpness on Gerzon ETFs and Zauner SIC-P", AIRR.SCIENCE record ARR-2026-484Y437PT496ZRHP, https://airr.science/papers/ARR-2026-484Y437PT496ZRHP/ (DOI: 10.5281/zenodo.24731480) â€” src/lean/Projective2DesignKyFanCore.lean#L15-L21

import Definitions.hex_8c.hex_4e.Def_Projective2DesignKyFanCore_96ZRHP

open Projective2DesignKyFan

theorem Projective2DesignKyFan.int_sq_nonneg (x : Int) : 0 ≤ x * x := by sorry
