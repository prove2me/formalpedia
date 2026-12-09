-- Prove2me | Theorems.hex_6d.hex_65.Thm_SimplicialHodgeSNFCore_simplex_up_down_rank_eq
-- name    : SimplicialHodgeSNFCore.simplex_up_down_rank_eq
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T12:09:34.828619+00:00
-- url     : https://prove2.me/theorems/6d65fe87-43da-5c93-8481-abdf92d954e8
-- title:
--   Simplex up down rank eq: Exact rank equality between L_{d-1}^up and L_d^down on Delta_{n-1}^{(d)}:
-- statement:
--   Exact rank equality between L_{d-1}^up and L_d^down on Delta_{n-1}^{(d)}:
--       C(n-2, d-1) + C(n-2, d) = C(n-1, d) for 1 <= d and 2 <= n.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SimplicialHodgeSNFCore.simplex_up_down_rank_eq` from `src/lean/SimplicialHodgeSNFCore.lean` (`ARR-2026-56T6CSKCZD8ETSNE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Combinatorial Hodge Laplacians on Simplicial Complexes: Exact Join Kunneth Splitting, m-Point Suspension Factorization,", AIRR.SCIENCE record ARR-2026-56T6CSKCZD8ETSNE, https://airr.science/papers/ARR-2026-56T6CSKCZD8ETSNE/ â€” src/lean/SimplicialHodgeSNFCore.lean#L232-L238

import Definitions.hex_ee.hex_3a.Def_SimplicialHodgeSNFCore_8ETSNE

open SimplicialHodgeSNFCore

theorem SimplicialHodgeSNFCore.simplex_up_down_rank_eq (n d : Nat) (hn : 2 <= n) (hd : 1 <= d) :
    binom (n - 2) (d - 1) + binom (n - 2) d = binom (n - 1) d := by sorry
