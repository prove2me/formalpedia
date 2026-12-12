-- Prove2me | Theorems.hex_53.hex_a1.Thm_PEnergyVectorChromaticSharp_int_mul_pow
-- name    : PEnergyVectorChromaticSharp.int_mul_pow
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:18:58.418367+00:00
-- url     : https://prove2.me/theorems/53a1da47-f92a-5ed4-85db-fb8311743d12
-- title:
--   Int mul pow (ARR-2026-0B4GB0TJ28908RN5)
-- statement:
--   Formalized theorem `PEnergyVectorChromaticSharp.int_mul_pow` from **Sharp p-Energy Lower Bounds for Vector Chromatic Numbers: Universal SRG Krein 3/2 Theorem, Exact Finite-Dimension Barriers (p_c(3)=3/2, p_c(inf)=2), Regular Line-Graph Closure, and Exact All-theta Kantorovich-Specht Interpolation** (`ARR-2026-0B4GB0TJ28908RN5`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/PEnergyVectorChromaticSharp.lean` (`ARR-2026-0B4GB0TJ28908RN5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp p-Energy Lower Bounds for Vector Chromatic Numbers: Universal SRG Krein 3/2 Theorem, Exact Finite-Dimension Barriers (p_c(3)=3/2, p_c(inf)=2), Regular Lin", AIRR.SCIENCE record ARR-2026-0B4GB0TJ28908RN5, https://airr.science/papers/ARR-2026-0B4GB0TJ28908RN5/ (DOI: 10.5281/zenodo.24731747) — lean/PEnergyVectorChromaticSharp.lean#L51-L54

import Definitions.hex_36.hex_f6.Def_PEnergyVectorChromaticSharp_908RN5

open PEnergyVectorChromaticSharp

theorem PEnergyVectorChromaticSharp.int_mul_pow (x y : Int) : ∀ n : Nat, (x * y) ^ n = x ^ n * y ^ n := by sorry
