-- Prove2me | Theorems.hex_d8.hex_ad.Thm_MetricGraphVertexZetaSharp_catalan_denominator_factorization
-- name    : MetricGraphVertexZetaSharp.catalan_denominator_factorization
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T10:21:06.848429+00:00
-- url     : https://prove2.me/theorems/d8ad6053-b520-58d0-9352-0b1a13faf480
-- title:
--   Catalan denominator factorization: Exact quadratic factorization of the resolvent denominator under z = t(1 - t):
-- statement:
--   Exact quadratic factorization of the resolvent denominator under z = t(1 - t):
--       (d - 1) - d^2 * t * (1 - t) = (d * t - 1) * (d * t - (d - 1)).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MetricGraphVertexZetaSharp.catalan_denominator_factorization` from `lean/MetricGraphVertexZetaSharp.lean` (`ARR-2026-1EFAR77BXS8PK95F`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Birman-Krein Vertex Spectral Zeta Function, All-Integer Closed Forms, Catalan-Algebraic Moments, and Dipole/Star Kirchhoff Asymptotics for Metric Graphs", AIRR.SCIENCE record ARR-2026-1EFAR77BXS8PK95F, https://airr.science/papers/ARR-2026-1EFAR77BXS8PK95F/ (DOI: 10.5281/zenodo.24731789) — lean/MetricGraphVertexZetaSharp.lean#L96-L111

import Definitions.hex_bb.hex_0e.Def_MetricGraphVertexZetaSharp_8PK95F

open MetricGraphVertexZetaSharp

theorem MetricGraphVertexZetaSharp.catalan_denominator_factorization (d t : Int) :
    (d - 1) - d * d * (t * (1 - t)) = (d * t - 1) * (d * t - (d - 1)) := by sorry
