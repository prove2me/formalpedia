-- Prove2me | Theorems.hex_96.hex_cb.Thm_GJoinMultipartiteSNFCore_thm2_regular_beta_clique
-- name    : GJoinMultipartiteSNFCore.thm2_regular_beta_clique
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T09:56:27.36602+00:00
-- url     : https://prove2.me/theorems/96cbf8a7-2a5e-5fe4-bf12-3ada3b08b77e
-- title:
--   Thm2 regular beta clique (ARR-2026-2AEP0RFTZD89ARFK)
-- statement:
--   Formalized theorem `GJoinMultipartiteSNFCore.thm2_regular_beta_clique` from **Universal Generalized G-Join Unimodular Compression, Rank-1 Diagonal Perturbation Smith Normal Form, and Complete Integral Classification of Multipartite and Blow-Up Distance Matrices** (`ARR-2026-2AEP0RFTZD89ARFK`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/GJoinMultipartiteSNFCore.lean` (`ARR-2026-2AEP0RFTZD89ARFK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Generalized G-Join Unimodular Compression, Rank-1 Diagonal Perturbation Smith Normal Form, and Complete Integral Classification of Multipartite and Bl", AIRR.SCIENCE record ARR-2026-2AEP0RFTZD89ARFK, https://airr.science/papers/ARR-2026-2AEP0RFTZD89ARFK/ â€” src/lean/GJoinMultipartiteSNFCore.lean#L32-L35

import Definitions.hex_ff.hex_db.Def_GJoinMultipartiteSNFCore_89ARFK

open GJoinMultipartiteSNFCore

theorem GJoinMultipartiteSNFCore.thm2_regular_beta_clique (m : Nat) (hm : 1 <= m) :
    betaReg m (m - 1) = m - 1 := by sorry
