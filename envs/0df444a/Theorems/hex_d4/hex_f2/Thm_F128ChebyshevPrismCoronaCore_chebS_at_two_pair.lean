-- Prove2me | Theorems.hex_d4.hex_f2.Thm_F128ChebyshevPrismCoronaCore_chebS_at_two_pair
-- name    : F128ChebyshevPrismCoronaCore.chebS_at_two_pair
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T22:19:32.687511+00:00
-- url     : https://prove2.me/theorems/d4f2a5fb-e67b-51d3-b7d4-28a0fe8fa012
-- title:
--   Cheb S at two pair: Auxiliary two-step claim for chebS 2
-- statement:
--   Auxiliary two-step claim for chebS 2.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F128ChebyshevPrismCoronaCore.chebS_at_two_pair` from `src/lean/ChebyshevPrismCoronaSNFCore.lean` (`ARR-2026-7RBKBDCJQF911900`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Chebyshev Smith Normal Forms of Path Prisms, Cycle Prisms, and Empty or Complete Coronas Across Adjacency, Laplacian, and Signless Laplacian Matrices", AIRR.SCIENCE record ARR-2026-7RBKBDCJQF911900, https://airr.science/papers/ARR-2026-7RBKBDCJQF911900/ â€” src/lean/ChebyshevPrismCoronaSNFCore.lean#L63-L73

import Definitions.hex_b9.hex_f2.Def_ChebyshevPrismCoronaSNFCore_911900

open F128ChebyshevPrismCoronaCore

theorem F128ChebyshevPrismCoronaCore.chebS_at_two_pair (k : Nat) :
    chebS 2 k = (k : Int) + 1 ∧ chebS 2 (k + 1) = (k : Int) + 2 := by sorry
