-- Prove2me | Theorems.hex_78.hex_20.Thm_PEnergyVectorChromaticSharp_geomSum_sub_rev
-- name    : PEnergyVectorChromaticSharp.geomSum_sub_rev
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:21:00.821858+00:00
-- url     : https://prove2.me/theorems/78204a4b-3478-5ea2-a2a3-771a92bd7d03
-- title:
--   Geom Sum sub rev (ARR-2026-0B4GB0TJ28908RN5)
-- statement:
--   Formalized theorem `PEnergyVectorChromaticSharp.geomSum_sub_rev` from **Sharp p-Energy Lower Bounds for Vector Chromatic Numbers: Universal SRG Krein 3/2 Theorem, Exact Finite-Dimension Barriers (p_c(3)=3/2, p_c(inf)=2), Regular Line-Graph Closure, and Exact All-theta Kantorovich-Specht Interpolation** (`ARR-2026-0B4GB0TJ28908RN5`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/PEnergyVectorChromaticSharp.lean` (`ARR-2026-0B4GB0TJ28908RN5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp p-Energy Lower Bounds for Vector Chromatic Numbers: Universal SRG Krein 3/2 Theorem, Exact Finite-Dimension Barriers (p_c(3)=3/2, p_c(inf)=2), Regular Lin", AIRR.SCIENCE record ARR-2026-0B4GB0TJ28908RN5, https://airr.science/papers/ARR-2026-0B4GB0TJ28908RN5/ (DOI: 10.5281/zenodo.24731747) — lean/PEnergyVectorChromaticSharp.lean#L841-L845

import Definitions.hex_36.hex_f6.Def_PEnergyVectorChromaticSharp_908RN5

open PEnergyVectorChromaticSharp

theorem PEnergyVectorChromaticSharp.geomSum_sub_rev (A s : Int) (n : Nat) : (s - A) * geomSum A s n = s ^ n - A ^ n := by sorry
