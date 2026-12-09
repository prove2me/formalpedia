-- Prove2me | Theorems.hex_6e.hex_ce.Thm_FrontierF133_chebV4_quadratic_inv
-- name    : FrontierF133.chebV4_quadratic_inv
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-09T03:26:41.413226+00:00
-- url     : https://prove2.me/theorems/6ece0a12-1295-583d-badb-23574c2e9cb8
-- title:
--   Cheb V4 quadratic inv: 6. Chebyshev V_m(2) quadratic invariant: v_{k+1}^2 - 4*v_{k+1}*v_k + v_k^2 = -2
-- statement:
--   6. Chebyshev V_m(2) quadratic invariant: v_{k+1}^2 - 4*v_{k+1}*v_k + v_k^2 = -2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `FrontierF133.chebV4_quadratic_inv` from `src/lean/CrownMobiusSNFCore.lean` (`ARR-2026-5AHR0YSZ4A8X88DZ`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Integral Smith Normal Forms of Crown Graphs Across Adjacency, Laplacian, Signless Laplacian, and Distance Operators and of Mobius Ladders via Mod-6, Chebyshev, ", AIRR.SCIENCE record ARR-2026-5AHR0YSZ4A8X88DZ, https://airr.science/papers/ARR-2026-5AHR0YSZ4A8X88DZ/ (DOI: 10.5281/zenodo.24853553) â€” src/lean/CrownMobiusSNFCore.lean#L99-L106

import Definitions.hex_cd.hex_55.Def_CrownMobiusSNFCore_8X88DZ

open FrontierF133

theorem FrontierF133.chebV4_quadratic_inv (k : Nat) :
    chebV4 (k + 1) * chebV4 (k + 1) - 4 * chebV4 (k + 1) * chebV4 k + chebV4 k * chebV4 k = -2 := by sorry
