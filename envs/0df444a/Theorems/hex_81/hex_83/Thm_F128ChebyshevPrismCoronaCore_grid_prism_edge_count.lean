-- Prove2me | Theorems.hex_81.hex_83.Thm_F128ChebyshevPrismCoronaCore_grid_prism_edge_count
-- name    : F128ChebyshevPrismCoronaCore.grid_prism_edge_count
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T22:20:48.881961+00:00
-- url     : https://prove2.me/theorems/8183c660-011e-5b0d-94f2-2957d7f0c00e
-- title:
--   Grid prism edge count: 16. Grid prism edge count identity
-- statement:
--   16. Grid prism edge count identity.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F128ChebyshevPrismCoronaCore.grid_prism_edge_count` from `src/lean/ChebyshevPrismCoronaSNFCore.lean` (`ARR-2026-7RBKBDCJQF911900`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Chebyshev Smith Normal Forms of Path Prisms, Cycle Prisms, and Empty or Complete Coronas Across Adjacency, Laplacian, and Signless Laplacian Matrices", AIRR.SCIENCE record ARR-2026-7RBKBDCJQF911900, https://airr.science/papers/ARR-2026-7RBKBDCJQF911900/ â€” src/lean/ChebyshevPrismCoronaSNFCore.lean#L192-L193

import Definitions.hex_b9.hex_f2.Def_ChebyshevPrismCoronaSNFCore_911900

open F128ChebyshevPrismCoronaCore

theorem F128ChebyshevPrismCoronaCore.grid_prism_edge_count (eG n r : Nat) :
    r * eG + n * (r - 1) = eG * r + n * (r - 1) := by sorry
