-- Prove2me | Theorems.hex_a7.hex_67.Thm_MetricGraphVertexZetaSharp_catalan_numerator_cancellation
-- name    : MetricGraphVertexZetaSharp.catalan_numerator_cancellation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T10:21:12.241688+00:00
-- url     : https://prove2.me/theorems/a7676ce1-d090-547b-95dd-849a0742ce21
-- title:
--   Catalan numerator cancellation: Exact numerator cancellation of the spurious pole (d * t - (d - 1)):
-- statement:
--   Exact numerator cancellation of the spurious pole (d * t - (d - 1)):
--       (d - 1) * (1 - 2*t) + d * (d - 2) * (t * (1 - t)) = (d * t - (d - 1)) * (-(d - 2) * t - 1).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MetricGraphVertexZetaSharp.catalan_numerator_cancellation` from `lean/MetricGraphVertexZetaSharp.lean` (`ARR-2026-1EFAR77BXS8PK95F`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Birman-Krein Vertex Spectral Zeta Function, All-Integer Closed Forms, Catalan-Algebraic Moments, and Dipole/Star Kirchhoff Asymptotics for Metric Graphs", AIRR.SCIENCE record ARR-2026-1EFAR77BXS8PK95F, https://airr.science/papers/ARR-2026-1EFAR77BXS8PK95F/ (DOI: 10.5281/zenodo.24731789) — lean/MetricGraphVertexZetaSharp.lean#L113-L151

import Definitions.hex_bb.hex_0e.Def_MetricGraphVertexZetaSharp_8PK95F

open MetricGraphVertexZetaSharp

theorem MetricGraphVertexZetaSharp.catalan_numerator_cancellation (d t : Int) :
    (d - 1) * (1 - 2 * t) + d * (d - 2) * (t * (1 - t))
      = (d * t - (d - 1)) * (-(d - 2) * t - 1) := by sorry
