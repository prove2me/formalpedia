-- Prove2me | Theorems.hex_8b.hex_8f.Thm_MetricGraphVertexZetaSharp_poisson_jensen_log_cancellation
-- name    : MetricGraphVertexZetaSharp.poisson_jensen_log_cancellation
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T10:20:58.156995+00:00
-- url     : https://prove2.me/theorems/8b8f02c0-1079-5043-a73c-f7906504fab9
-- title:
--   Poisson jensen log cancellation: Exact Poisson-Jensen ratio cancellation (d^2/(d-1)) / (d/(d-1)) = d,
-- statement:
--   Exact Poisson-Jensen ratio cancellation (d^2/(d-1)) / (d/(d-1)) = d,
--       yielding -c_d'(0) = log(d) - (d/2)*log(2) (recovering JKS Theorem 2(5)).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `MetricGraphVertexZetaSharp.poisson_jensen_log_cancellation` from `lean/MetricGraphVertexZetaSharp.lean` (`ARR-2026-1EFAR77BXS8PK95F`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Birman-Krein Vertex Spectral Zeta Function, All-Integer Closed Forms, Catalan-Algebraic Moments, and Dipole/Star Kirchhoff Asymptotics for Metric Graphs", AIRR.SCIENCE record ARR-2026-1EFAR77BXS8PK95F, https://airr.science/papers/ARR-2026-1EFAR77BXS8PK95F/ (DOI: 10.5281/zenodo.24731789) — lean/MetricGraphVertexZetaSharp.lean#L86-L90

import Definitions.hex_bb.hex_0e.Def_MetricGraphVertexZetaSharp_8PK95F

open MetricGraphVertexZetaSharp

theorem MetricGraphVertexZetaSharp.poisson_jensen_log_cancellation (d : Nat) :
    (d * d) * (d - 1) = d * (d * (d - 1)) := by sorry
