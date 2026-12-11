-- Prove2me | Theorems.hex_61.hex_f9.Thm_MetricGraphVertexZetaSharp_binomNat_ge_one
-- name    : MetricGraphVertexZetaSharp.binomNat_ge_one
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T10:21:32.013671+00:00
-- url     : https://prove2.me/theorems/61f9d8a5-45f4-531f-be5b-91f6ea3d8b7a
-- title:
--   Binom Nat ge one (ARR-2026-1EFAR77BXS8PK95F)
-- statement:
--   Formalized theorem `MetricGraphVertexZetaSharp.binomNat_ge_one` from **Exact Birman-Krein Vertex Spectral Zeta Function, All-Integer Closed Forms, Catalan-Algebraic Moments, and Dipole/Star Kirchhoff Asymptotics for Metric Graphs** (`ARR-2026-1EFAR77BXS8PK95F`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/MetricGraphVertexZetaSharp.lean` (`ARR-2026-1EFAR77BXS8PK95F`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Birman-Krein Vertex Spectral Zeta Function, All-Integer Closed Forms, Catalan-Algebraic Moments, and Dipole/Star Kirchhoff Asymptotics for Metric Graphs", AIRR.SCIENCE record ARR-2026-1EFAR77BXS8PK95F, https://airr.science/papers/ARR-2026-1EFAR77BXS8PK95F/ (DOI: 10.5281/zenodo.24731789) — lean/MetricGraphVertexZetaSharp.lean#L271-L285

import Definitions.hex_bb.hex_0e.Def_MetricGraphVertexZetaSharp_8PK95F

open MetricGraphVertexZetaSharp

theorem MetricGraphVertexZetaSharp.binomNat_ge_one : ∀ n k : Nat, k <= n → binomNat n k >= 1 := by sorry
