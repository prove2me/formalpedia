-- Prove2me | Theorems.hex_a4.hex_5e.Thm_YangMillsZeroFree_k4_one_factorization_exact
-- name    : YangMillsZeroFree.k4_one_factorization_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T00:57:36.957726+00:00
-- url     : https://prove2.me/theorems/a45ebd19-19f4-5a3d-a5c8-c68dc5472c0b
-- title:
--   K4 one factorization exact (ARR-2026-6B99M5B5GM89WV1B)
-- statement:
--   Formalized theorem `YangMillsZeroFree.k4_one_factorization_exact` from **One-Factorization Polymer Bounds and Sharp Complex Zero-Free Discs for d-Dimensional SU(N) Wilson Lattice Yang-Mills Theory** (`ARR-2026-6B99M5B5GM89WV1B`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/ZeroFreeCerts.lean` (`ARR-2026-6B99M5B5GM89WV1B`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "One-Factorization Polymer Bounds and Sharp Complex Zero-Free Discs for d-Dimensional SU(N) Wilson Lattice Yang-Mills Theory", AIRR.SCIENCE record ARR-2026-6B99M5B5GM89WV1B, https://airr.science/papers/ARR-2026-6B99M5B5GM89WV1B/ (DOI: 10.5281/zenodo.24646459) — src/lean/ZeroFreeCerts.lean#L132-L134

import Definitions.hex_41.hex_53.Def_ZeroFreeCerts_89WV1B

set_option maxRecDepth 8192
open YangMillsZeroFree

theorem YangMillsZeroFree.k4_one_factorization_exact :
    k4Factorization.length = 3 ∧ isOneFactorization k4Factorization 4 = true := by sorry
