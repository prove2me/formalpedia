-- Prove2me | Theorems.hex_b9.hex_42.Thm_SimplicialHodgeSNFCore_multipartite_k1_top_factor
-- name    : SimplicialHodgeSNFCore.multipartite_k1_top_factor
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T12:08:04.823708+00:00
-- url     : https://prove2.me/theorems/b9425a84-4ef0-5779-be11-767b0ba10918
-- title:
--   Multipartite k1 top factor: Balanced K_{m^r} k=1 parameter identity: a + m*b = r*(r-1)*m^2 where c=(r-2)*m, a=c*(c+m), b=2*(c+m)
-- statement:
--   Balanced K_{m^r} k=1 parameter identity: a + m*b = r*(r-1)*m^2 where c=(r-2)*m, a=c*(c+m), b=2*(c+m).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SimplicialHodgeSNFCore.multipartite_k1_top_factor` from `src/lean/SimplicialHodgeSNFCore.lean` (`ARR-2026-56T6CSKCZD8ETSNE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Combinatorial Hodge Laplacians on Simplicial Complexes: Exact Join Kunneth Splitting, m-Point Suspension Factorization,", AIRR.SCIENCE record ARR-2026-56T6CSKCZD8ETSNE, https://airr.science/papers/ARR-2026-56T6CSKCZD8ETSNE/ â€” src/lean/SimplicialHodgeSNFCore.lean#L65-L86

import Definitions.hex_ee.hex_3a.Def_SimplicialHodgeSNFCore_8ETSNE

open SimplicialHodgeSNFCore

theorem SimplicialHodgeSNFCore.multipartite_k1_top_factor (r m : Nat) (hr : 2 <= r) :
    (r - 2) * m * ((r - 2) * m + m) + m * (2 * ((r - 2) * m + m)) =
      r * (r - 1) * (m * m) := by sorry
