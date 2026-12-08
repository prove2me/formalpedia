-- Prove2me | Theorems.hex_65.hex_1e.Thm_F128ChebyshevPrismCoronaCore_chebS_at_minus_two
-- name    : F128ChebyshevPrismCoronaCore.chebS_at_minus_two
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T22:21:01.197212+00:00
-- url     : https://prove2.me/theorems/651e1577-86dc-55fe-91a2-7621e19c1e6c
-- title:
--   Cheb S at minus two: 7. Scalar Chebyshev S_k at x = -2 equals (-1)^k * (k + 1)
-- statement:
--   7. Scalar Chebyshev S_k at x = -2 equals (-1)^k * (k + 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F128ChebyshevPrismCoronaCore.chebS_at_minus_two` from `src/lean/ChebyshevPrismCoronaSNFCore.lean` (`ARR-2026-7RBKBDCJQF911900`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Chebyshev Smith Normal Forms of Path Prisms, Cycle Prisms, and Empty or Complete Coronas Across Adjacency, Laplacian, and Signless Laplacian Matrices", AIRR.SCIENCE record ARR-2026-7RBKBDCJQF911900, https://airr.science/papers/ARR-2026-7RBKBDCJQF911900/ â€” src/lean/ChebyshevPrismCoronaSNFCore.lean#L102-L104

import Definitions.hex_b9.hex_f2.Def_ChebyshevPrismCoronaSNFCore_911900

open F128ChebyshevPrismCoronaCore

theorem F128ChebyshevPrismCoronaCore.chebS_at_minus_two (k : Nat) :
    chebS (-2) k = if k % 2 = 0 then (k : Int) + 1 else -((k : Int) + 1) := by sorry
