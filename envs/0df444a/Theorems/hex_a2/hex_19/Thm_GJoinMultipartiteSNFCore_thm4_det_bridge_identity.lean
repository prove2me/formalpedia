-- Prove2me | Theorems.hex_a2.hex_19.Thm_GJoinMultipartiteSNFCore_thm4_det_bridge_identity
-- name    : GJoinMultipartiteSNFCore.thm4_det_bridge_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T09:57:49.901921+00:00
-- url     : https://prove2.me/theorems/a219a2d9-3d54-50bd-8c08-b16ddcb21d49
-- title:
--   Thm4 det bridge identity: Theorem 4b: Universal Determinant Identity linking reduced core A_{r+1}
-- statement:
--   Theorem 4b: Universal Determinant Identity linking reduced core A_{r+1}
--       to the exact multipartite determinant formula (s = 0, all m_u != 2).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `GJoinMultipartiteSNFCore.thm4_det_bridge_identity` from `src/lean/GJoinMultipartiteSNFCore.lean` (`ARR-2026-2AEP0RFTZD89ARFK`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Generalized G-Join Unimodular Compression, Rank-1 Diagonal Perturbation Smith Normal Form, and Complete Integral Classification of Multipartite and Bl", AIRR.SCIENCE record ARR-2026-2AEP0RFTZD89ARFK, https://airr.science/papers/ARR-2026-2AEP0RFTZD89ARFK/ â€” src/lean/GJoinMultipartiteSNFCore.lean#L99-L110

import Definitions.hex_ff.hex_db.Def_GJoinMultipartiteSNFCore_89ARFK

open GJoinMultipartiteSNFCore

theorem GJoinMultipartiteSNFCore.thm4_det_bridge_identity (q r P S_inv : Int) :
    ((1 - q) * P + r * P + 2 * S_inv) = -((q - r - 1) * P - 2 * S_inv) := by sorry
