-- Prove2me | Theorems.hex_bc.hex_de.Thm_PEnergyVectorChromaticSharp_disjoint_union_preserves_p_energy_bound
-- name    : PEnergyVectorChromaticSharp.disjoint_union_preserves_p_energy_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:20:09.873911+00:00
-- url     : https://prove2.me/theorems/bcde1d72-f5d7-50d4-8243-d32479760187
-- title:
--   Disjoint union preserves p energy bound: ! ### Theorem 10: Disjoint-union convexity preservation
-- statement:
--   ! ### Theorem 10: Disjoint-union convexity preservation
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `PEnergyVectorChromaticSharp.disjoint_union_preserves_p_energy_bound` from `lean/PEnergyVectorChromaticSharp.lean` (`ARR-2026-0B4GB0TJ28908RN5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp p-Energy Lower Bounds for Vector Chromatic Numbers: Universal SRG Krein 3/2 Theorem, Exact Finite-Dimension Barriers (p_c(3)=3/2, p_c(inf)=2), Regular Lin", AIRR.SCIENCE record ARR-2026-0B4GB0TJ28908RN5, https://airr.science/papers/ARR-2026-0B4GB0TJ28908RN5/ (DOI: 10.5281/zenodo.24731747) — lean/PEnergyVectorChromaticSharp.lean#L639-L648

import Definitions.hex_36.hex_f6.Def_PEnergyVectorChromaticSharp_908RN5

open PEnergyVectorChromaticSharp

theorem PEnergyVectorChromaticSharp.disjoint_union_preserves_p_energy_bound
    (U E1p E1m E2p E2m a b : Int)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : E1p ≤ U * E1m) (h2 : E2p ≤ U * E2m) :
    a * E1p + b * E2p ≤ U * (a * E1m + b * E2m) := by sorry
