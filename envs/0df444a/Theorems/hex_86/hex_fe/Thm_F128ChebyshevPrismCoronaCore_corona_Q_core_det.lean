-- Prove2me | Theorems.hex_86.hex_fe.Thm_F128ChebyshevPrismCoronaCore_corona_Q_core_det
-- name    : F128ChebyshevPrismCoronaCore.corona_Q_core_det
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-08T22:20:18.511308+00:00
-- url     : https://prove2.me/theorems/86fe3314-73bf-5410-a6b8-db31ea7a8e15
-- title:
--   Corona Q core det: 11. Exact scalar determinant of complete corona Q core at signless eigenvalue q
-- statement:
--   11. Exact scalar determinant of complete corona Q core at signless eigenvalue q.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `F128ChebyshevPrismCoronaCore.corona_Q_core_det` from `src/lean/ChebyshevPrismCoronaSNFCore.lean` (`ARR-2026-7RBKBDCJQF911900`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Chebyshev Smith Normal Forms of Path Prisms, Cycle Prisms, and Empty or Complete Coronas Across Adjacency, Laplacian, and Signless Laplacian Matrices", AIRR.SCIENCE record ARR-2026-7RBKBDCJQF911900, https://airr.science/papers/ARR-2026-7RBKBDCJQF911900/ â€” src/lean/ChebyshevPrismCoronaSNFCore.lean#L155-L163

import Definitions.hex_b9.hex_f2.Def_ChebyshevPrismCoronaSNFCore_911900

open F128ChebyshevPrismCoronaCore

theorem F128ChebyshevPrismCoronaCore.corona_Q_core_det (q m : Int) :
    0 - (-(2 * m - 1) * q - m * (2 * m - 2)) * (-(m - 1)) =
      -((m - 1) * ((2 * m - 1) * q + 2 * m * (m - 1))) := by sorry
