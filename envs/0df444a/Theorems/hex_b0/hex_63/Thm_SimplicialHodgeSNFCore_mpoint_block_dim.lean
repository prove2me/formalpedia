-- Prove2me | Theorems.hex_b0.hex_63.Thm_SimplicialHodgeSNFCore_mpoint_block_dim
-- name    : SimplicialHodgeSNFCore.mpoint_block_dim
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T12:07:18.71758+00:00
-- url     : https://prove2.me/theorems/b0639401-23e1-59f4-9e54-8a28b7e6b07a
-- title:
--   Mpoint block dim: Coordinate balance for Theorem 3.1(i): r + (m - 2) * r + r = m * r for m >= 2
-- statement:
--   Coordinate balance for Theorem 3.1(i): r + (m - 2) * r + r = m * r for m >= 2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SimplicialHodgeSNFCore.mpoint_block_dim` from `src/lean/SimplicialHodgeSNFCore.lean` (`ARR-2026-56T6CSKCZD8ETSNE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Combinatorial Hodge Laplacians on Simplicial Complexes: Exact Join Kunneth Splitting, m-Point Suspension Factorization,", AIRR.SCIENCE record ARR-2026-56T6CSKCZD8ETSNE, https://airr.science/papers/ARR-2026-56T6CSKCZD8ETSNE/ â€” src/lean/SimplicialHodgeSNFCore.lean#L25-L31

import Definitions.hex_ee.hex_3a.Def_SimplicialHodgeSNFCore_8ETSNE

open SimplicialHodgeSNFCore

theorem SimplicialHodgeSNFCore.mpoint_block_dim (m r : Nat) (hm : 2 <= m) :
    r + (m - 2) * r + r = m * r := by sorry
