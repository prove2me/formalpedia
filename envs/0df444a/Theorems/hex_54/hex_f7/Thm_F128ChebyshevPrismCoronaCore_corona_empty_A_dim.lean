-- Prove2me | Theorems.hex_54.hex_f7.Thm_F128ChebyshevPrismCoronaCore_corona_empty_A_dim
-- name    : F128ChebyshevPrismCoronaCore.corona_empty_A_dim
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T22:18:59.920358+00:00
-- url     : https://prove2.me/theorems/54f73e20-2c62-525c-bfc8-3db067157fbf
-- title:
--   Corona empty A dim: 3. Empty corona adjacency order decomposition: 2n + n*(m-1) = n*(m+1)
-- statement:
--   3. Empty corona adjacency order decomposition: 2n + n*(m-1) = n*(m+1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F128ChebyshevPrismCoronaCore.corona_empty_A_dim` from `src/lean/ChebyshevPrismCoronaSNFCore.lean` (`ARR-2026-7RBKBDCJQF911900`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Chebyshev Smith Normal Forms of Path Prisms, Cycle Prisms, and Empty or Complete Coronas Across Adjacency, Laplacian, and Signless Laplacian Matrices", AIRR.SCIENCE record ARR-2026-7RBKBDCJQF911900, https://airr.science/papers/ARR-2026-7RBKBDCJQF911900/ â€” src/lean/ChebyshevPrismCoronaSNFCore.lean#L36-L42

import Definitions.hex_b9.hex_f2.Def_ChebyshevPrismCoronaSNFCore_911900

open F128ChebyshevPrismCoronaCore

theorem F128ChebyshevPrismCoronaCore.corona_empty_A_dim (n m : Nat) (hm : 1 <= m) :
    2 * n + n * (m - 1) = n * (m + 1) := by sorry
