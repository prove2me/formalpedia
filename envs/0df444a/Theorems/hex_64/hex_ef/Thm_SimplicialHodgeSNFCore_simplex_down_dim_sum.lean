-- Prove2me | Theorems.hex_64.hex_ef.Thm_SimplicialHodgeSNFCore_simplex_down_dim_sum
-- name    : SimplicialHodgeSNFCore.simplex_down_dim_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T12:09:22.508892+00:00
-- url     : https://prove2.me/theorems/64efdfc2-a679-5efd-b7f1-05e79d270519
-- title:
--   Simplex down dim sum: Pascal identity for simplex down-Laplacian rank + nullity:
-- statement:
--   Pascal identity for simplex down-Laplacian rank + nullity:
--       C(n-2, d) + C(n-2, d-1) + C(n-1, d+1) = C(n, d+1) for 1 <= d and 2 <= n.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SimplicialHodgeSNFCore.simplex_down_dim_sum` from `src/lean/SimplicialHodgeSNFCore.lean` (`ARR-2026-56T6CSKCZD8ETSNE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Combinatorial Hodge Laplacians on Simplicial Complexes: Exact Join Kunneth Splitting, m-Point Suspension Factorization,", AIRR.SCIENCE record ARR-2026-56T6CSKCZD8ETSNE, https://airr.science/papers/ARR-2026-56T6CSKCZD8ETSNE/ â€” src/lean/SimplicialHodgeSNFCore.lean#L181-L191

import Definitions.hex_ee.hex_3a.Def_SimplicialHodgeSNFCore_8ETSNE

open SimplicialHodgeSNFCore

theorem SimplicialHodgeSNFCore.simplex_down_dim_sum (n d : Nat) (hn : 2 <= n) (hd : 1 <= d) :
    binom (n - 2) d + binom (n - 2) (d - 1) + binom (n - 1) (d + 1) =
      binom n (d + 1) := by sorry
