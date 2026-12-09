-- Prove2me | Theorems.hex_6f.hex_8f.Thm_SimplicialHodgeSNFCore_multipartite_k1_block_dim
-- name    : SimplicialHodgeSNFCore.multipartite_k1_block_dim
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T12:09:46.726767+00:00
-- url     : https://prove2.me/theorems/6f8f4601-a3b3-5d39-b1d9-0583f078270f
-- title:
--   Multipartite k1 block dim: Pair count per block in balanced K_{m^r} at k=1: m + (m-2)*m + m = m*m for m >= 2
-- statement:
--   Pair count per block in balanced K_{m^r} at k=1: m + (m-2)*m + m = m*m for m >= 2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SimplicialHodgeSNFCore.multipartite_k1_block_dim` from `src/lean/SimplicialHodgeSNFCore.lean` (`ARR-2026-56T6CSKCZD8ETSNE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Combinatorial Hodge Laplacians on Simplicial Complexes: Exact Join Kunneth Splitting, m-Point Suspension Factorization,", AIRR.SCIENCE record ARR-2026-56T6CSKCZD8ETSNE, https://airr.science/papers/ARR-2026-56T6CSKCZD8ETSNE/ â€” src/lean/SimplicialHodgeSNFCore.lean#L88-L91

import Definitions.hex_ee.hex_3a.Def_SimplicialHodgeSNFCore_8ETSNE

open SimplicialHodgeSNFCore

theorem SimplicialHodgeSNFCore.multipartite_k1_block_dim (m : Nat) (hm : 2 <= m) :
    m + (m - 2) * m + m = m * m := by sorry
