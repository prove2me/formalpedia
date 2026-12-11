-- Prove2me | Theorems.hex_a7.hex_db.Thm_MetricGraphVertexZetaSharp_hypergeom_arg_perfect_square
-- name    : MetricGraphVertexZetaSharp.hypergeom_arg_perfect_square
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T10:20:23.788073+00:00
-- url     : https://prove2.me/theorems/a7dbda61-84d3-5dee-b2f5-cbe0a139f691
-- title:
--   Hypergeom arg perfect square: For every d >= 2, d^2 - 4(d - 1) = (d - 2)^2, hence for d >= 3, lambda_*(d) = d^2/(d-1) > 4
-- statement:
--   For every d >= 2, d^2 - 4(d - 1) = (d - 2)^2, hence for d >= 3, lambda_*(d) = d^2/(d-1) > 4.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MetricGraphVertexZetaSharp.hypergeom_arg_perfect_square` from `lean/MetricGraphVertexZetaSharp.lean` (`ARR-2026-1EFAR77BXS8PK95F`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Birman-Krein Vertex Spectral Zeta Function, All-Integer Closed Forms, Catalan-Algebraic Moments, and Dipole/Star Kirchhoff Asymptotics for Metric Graphs", AIRR.SCIENCE record ARR-2026-1EFAR77BXS8PK95F, https://airr.science/papers/ARR-2026-1EFAR77BXS8PK95F/ (DOI: 10.5281/zenodo.24731789) — lean/MetricGraphVertexZetaSharp.lean#L29-L41

import Definitions.hex_bb.hex_0e.Def_MetricGraphVertexZetaSharp_8PK95F

open MetricGraphVertexZetaSharp

theorem MetricGraphVertexZetaSharp.hypergeom_arg_perfect_square (d : Nat) (hd : d >= 2) :
    d * d = 4 * (d - 1) + (d - 2) * (d - 2) := by sorry
