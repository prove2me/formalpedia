-- Prove2me | Theorems.hex_8d.hex_5d.Thm_SimplicialHodgeSNFCore_cross_k2_g3_div_top
-- name    : SimplicialHodgeSNFCore.cross_k2_g3_div_top
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T12:08:25.407201+00:00
-- url     : https://prove2.me/theorems/8d5dcd2a-d4d9-5f11-8e04-033531055c1e
-- title:
--   Cross k2 g3 div top: Cross-polytope k=2 divisibility: g3 = gcd(3, 2*s) divides s*(2*s + 6) for all s
-- statement:
--   Cross-polytope k=2 divisibility: g3 = gcd(3, 2*s) divides s*(2*s + 6) for all s.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SimplicialHodgeSNFCore.cross_k2_g3_div_top` from `src/lean/SimplicialHodgeSNFCore.lean` (`ARR-2026-56T6CSKCZD8ETSNE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Integral Smith Normal Forms of Combinatorial Hodge Laplacians on Simplicial Complexes: Exact Join Kunneth Splitting, m-Point Suspension Factorization,", AIRR.SCIENCE record ARR-2026-56T6CSKCZD8ETSNE, https://airr.science/papers/ARR-2026-56T6CSKCZD8ETSNE/ â€” src/lean/SimplicialHodgeSNFCore.lean#L117-L124

import Definitions.hex_ee.hex_3a.Def_SimplicialHodgeSNFCore_8ETSNE

open SimplicialHodgeSNFCore

theorem SimplicialHodgeSNFCore.cross_k2_g3_div_top (s : Nat) :
    Nat.gcd 3 (2 * s) ∣ s * (2 * s + 6) := by sorry
