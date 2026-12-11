-- Prove2me | Theorems.hex_a3.hex_5b.Thm_MetricGraphVertexZetaSharp_catalan_gf_master_identity
-- name    : MetricGraphVertexZetaSharp.catalan_gf_master_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T10:21:18.856211+00:00
-- url     : https://prove2.me/theorems/a35bd5d0-8172-5bc1-be64-9b8777d96084
-- title:
--   Catalan gf master identity: Master Catalan Generating Function Identity (ALL d, t in Int):
-- statement:
--   Master Catalan Generating Function Identity (ALL d, t in Int):
--       2*(1 + (d - 2)*t)*(1 - 2*t) - d*(1 - d*t) - (2 - d)*(1 - d*t)*(1 - 2*t)^2
--         = 4 * d * (d - 2) * t^2 * (1 - t).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MetricGraphVertexZetaSharp.catalan_gf_master_identity` from `lean/MetricGraphVertexZetaSharp.lean` (`ARR-2026-1EFAR77BXS8PK95F`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Birman-Krein Vertex Spectral Zeta Function, All-Integer Closed Forms, Catalan-Algebraic Moments, and Dipole/Star Kirchhoff Asymptotics for Metric Graphs", AIRR.SCIENCE record ARR-2026-1EFAR77BXS8PK95F, https://airr.science/papers/ARR-2026-1EFAR77BXS8PK95F/ (DOI: 10.5281/zenodo.24731789) — lean/MetricGraphVertexZetaSharp.lean#L153-L232

import Definitions.hex_bb.hex_0e.Def_MetricGraphVertexZetaSharp_8PK95F

open MetricGraphVertexZetaSharp

theorem MetricGraphVertexZetaSharp.catalan_gf_master_identity (d t : Int) :
    2 * (1 + (d - 2) * t) * (1 - 2 * t) - d * (1 - d * t)
      - (2 - d) * ((1 - d * t) * ((1 - 2 * t) * (1 - 2 * t)))
      = 4 * d * (d - 2) * (t * t * (1 - t)) := by sorry
