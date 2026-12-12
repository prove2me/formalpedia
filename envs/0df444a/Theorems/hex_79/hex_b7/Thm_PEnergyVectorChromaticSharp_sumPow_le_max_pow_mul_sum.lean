-- Prove2me | Theorems.hex_79.hex_b7.Thm_PEnergyVectorChromaticSharp_sumPow_le_max_pow_mul_sum
-- name    : PEnergyVectorChromaticSharp.sumPow_le_max_pow_mul_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:21:15.495511+00:00
-- url     : https://prove2.me/theorems/79b726cc-87f0-57c0-88f1-f0f8252d86d9
-- title:
--   Sum Pow le max pow mul sum (ARR-2026-0B4GB0TJ28908RN5)
-- statement:
--   Formalized theorem `PEnergyVectorChromaticSharp.sumPow_le_max_pow_mul_sum` from **Sharp p-Energy Lower Bounds for Vector Chromatic Numbers: Universal SRG Krein 3/2 Theorem, Exact Finite-Dimension Barriers (p_c(3)=3/2, p_c(inf)=2), Regular Line-Graph Closure, and Exact All-theta Kantorovich-Specht Interpolation** (`ARR-2026-0B4GB0TJ28908RN5`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/PEnergyVectorChromaticSharp.lean` (`ARR-2026-0B4GB0TJ28908RN5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp p-Energy Lower Bounds for Vector Chromatic Numbers: Universal SRG Krein 3/2 Theorem, Exact Finite-Dimension Barriers (p_c(3)=3/2, p_c(inf)=2), Regular Lin", AIRR.SCIENCE record ARR-2026-0B4GB0TJ28908RN5, https://airr.science/papers/ARR-2026-0B4GB0TJ28908RN5/ (DOI: 10.5281/zenodo.24731747) — lean/PEnergyVectorChromaticSharp.lean#L593-L606

import Definitions.hex_36.hex_f6.Def_PEnergyVectorChromaticSharp_908RN5

open PEnergyVectorChromaticSharp

theorem PEnergyVectorChromaticSharp.sumPow_le_max_pow_mul_sum (k : Int) (hk : 0 ≤ k) (e : Nat) :
    ∀ ss : List Int, (∀ s ∈ ss, 0 ≤ s ∧ s ≤ k) ->
      sumPow (e + 1) ss ≤ k ^ e * sumPow 1 ss := by sorry
