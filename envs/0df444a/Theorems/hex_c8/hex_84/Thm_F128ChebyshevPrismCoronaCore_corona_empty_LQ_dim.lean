-- Prove2me | Theorems.hex_c8.hex_84.Thm_F128ChebyshevPrismCoronaCore_corona_empty_LQ_dim
-- name    : F128ChebyshevPrismCoronaCore.corona_empty_LQ_dim
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T22:19:12.353867+00:00
-- url     : https://prove2.me/theorems/c884f019-08c2-5fc4-bb57-d86b9fb71aed
-- title:
--   Corona empty LQ dim: 4. Empty corona L/Q order decomposition: m*n + n = n*(m+1)
-- statement:
--   4. Empty corona L/Q order decomposition: m*n + n = n*(m+1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F128ChebyshevPrismCoronaCore.corona_empty_LQ_dim` from `src/lean/ChebyshevPrismCoronaSNFCore.lean` (`ARR-2026-7RBKBDCJQF911900`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Chebyshev Smith Normal Forms of Path Prisms, Cycle Prisms, and Empty or Complete Coronas Across Adjacency, Laplacian, and Signless Laplacian Matrices", AIRR.SCIENCE record ARR-2026-7RBKBDCJQF911900, https://airr.science/papers/ARR-2026-7RBKBDCJQF911900/ â€” src/lean/ChebyshevPrismCoronaSNFCore.lean#L45-L49

import Definitions.hex_b9.hex_f2.Def_ChebyshevPrismCoronaSNFCore_911900

open F128ChebyshevPrismCoronaCore

theorem F128ChebyshevPrismCoronaCore.corona_empty_LQ_dim (n m : Nat) :
    m * n + n = n * (m + 1) := by sorry
