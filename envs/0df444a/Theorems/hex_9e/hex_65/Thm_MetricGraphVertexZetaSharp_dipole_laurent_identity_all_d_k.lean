-- Prove2me | Theorems.hex_9e.hex_65.Thm_MetricGraphVertexZetaSharp_dipole_laurent_identity_all_d_k
-- name    : MetricGraphVertexZetaSharp.dipole_laurent_identity_all_d_k
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T10:21:53.283018+00:00
-- url     : https://prove2.me/theorems/9e655016-5312-54a5-a889-d4cfc3b99d1d
-- title:
--   Dipole laurent identity all d k: Exact All-d, All-k Dipole Laurent Decomposition (cleared of denominators in Int):
-- statement:
--   Exact All-d, All-k Dipole Laurent Decomposition (cleared of denominators in Int):
--       zeta_{D_{d,k}}(1) = (d/6) k^2 - ((d-2)/(3d)) k - (d-1)(d^2-2)/(6d^2)
--                           + (d-1)(d-2) / (3 d^2 (d k - (d - 2))).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MetricGraphVertexZetaSharp.dipole_laurent_identity_all_d_k` from `lean/MetricGraphVertexZetaSharp.lean` (`ARR-2026-1EFAR77BXS8PK95F`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Birman-Krein Vertex Spectral Zeta Function, All-Integer Closed Forms, Catalan-Algebraic Moments, and Dipole/Star Kirchhoff Asymptotics for Metric Graphs", AIRR.SCIENCE record ARR-2026-1EFAR77BXS8PK95F, https://airr.science/papers/ARR-2026-1EFAR77BXS8PK95F/ (DOI: 10.5281/zenodo.24731789) — lean/MetricGraphVertexZetaSharp.lean#L431-L544

import Definitions.hex_bb.hex_0e.Def_MetricGraphVertexZetaSharp_8PK95F

open MetricGraphVertexZetaSharp

theorem MetricGraphVertexZetaSharp.dipole_laurent_identity_all_d_k (d k : Int) :
    d * (d * d * d * (k * k * k) - d * (d * d - 4) * (k * k)
          - (d * d * d - 3 * d * d + 6 * d - 6) * k + d * (d - 1) * (d - 2))
      = (d * d * d * (k * k) - 2 * d * (d - 2) * k - (d - 1) * (d * d - 2)) * (d * k - (d - 2))
        + 2 * (d - 1) * (d - 2) := by sorry
