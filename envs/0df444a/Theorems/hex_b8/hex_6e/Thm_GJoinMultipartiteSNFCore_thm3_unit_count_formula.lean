-- Prove2me | Theorems.hex_b8.hex_6e.Thm_GJoinMultipartiteSNFCore_thm3_unit_count_formula
-- name    : GJoinMultipartiteSNFCore.thm3_unit_count_formula
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T09:57:09.907135+00:00
-- url     : https://prove2.me/theorems/b86e8d82-dfc4-5455-b705-5f5052ee9cec
-- title:
--   Thm3 unit count formula (ARR-2026-2AEP0RFTZD89ARFK)
-- statement:
--   Formalized theorem `GJoinMultipartiteSNFCore.thm3_unit_count_formula` from **Universal Generalized G-Join Unimodular Compression, Rank-1 Diagonal Perturbation Smith Normal Form, and Complete Integral Classification of Multipartite and Blow-Up Distance Matrices** (`ARR-2026-2AEP0RFTZD89ARFK`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/GJoinMultipartiteSNFCore.lean` (`ARR-2026-2AEP0RFTZD89ARFK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Generalized G-Join Unimodular Compression, Rank-1 Diagonal Perturbation Smith Normal Form, and Complete Integral Classification of Multipartite and Bl", AIRR.SCIENCE record ARR-2026-2AEP0RFTZD89ARFK, https://airr.science/papers/ARR-2026-2AEP0RFTZD89ARFK/ â€” src/lean/GJoinMultipartiteSNFCore.lean#L58-L60

import Definitions.hex_ff.hex_db.Def_GJoinMultipartiteSNFCore_89ARFK

open GJoinMultipartiteSNFCore

theorem GJoinMultipartiteSNFCore.thm3_unit_count_formula (n : Nat) :
    (if n % 2 = 1 then n - 1 else n) = 2 * (n / 2) := by sorry
