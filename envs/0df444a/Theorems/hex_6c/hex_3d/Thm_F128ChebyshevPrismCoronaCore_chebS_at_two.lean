-- Prove2me | Theorems.hex_6c.hex_3d.Thm_F128ChebyshevPrismCoronaCore_chebS_at_two
-- name    : F128ChebyshevPrismCoronaCore.chebS_at_two
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T22:20:55.524316+00:00
-- url     : https://prove2.me/theorems/6c3dfde8-9030-5e30-b5f3-ece3bb606983
-- title:
--   Cheb S at two: 6. Scalar Chebyshev S_k at x = 2 equals k + 1
-- statement:
--   6. Scalar Chebyshev S_k at x = 2 equals k + 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F128ChebyshevPrismCoronaCore.chebS_at_two` from `src/lean/ChebyshevPrismCoronaSNFCore.lean` (`ARR-2026-7RBKBDCJQF911900`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Chebyshev Smith Normal Forms of Path Prisms, Cycle Prisms, and Empty or Complete Coronas Across Adjacency, Laplacian, and Signless Laplacian Matrices", AIRR.SCIENCE record ARR-2026-7RBKBDCJQF911900, https://airr.science/papers/ARR-2026-7RBKBDCJQF911900/ â€” src/lean/ChebyshevPrismCoronaSNFCore.lean#L76-L77

import Definitions.hex_b9.hex_f2.Def_ChebyshevPrismCoronaSNFCore_911900

open F128ChebyshevPrismCoronaCore

theorem F128ChebyshevPrismCoronaCore.chebS_at_two (k : Nat) : chebS 2 k = (k : Int) + 1 := by sorry
