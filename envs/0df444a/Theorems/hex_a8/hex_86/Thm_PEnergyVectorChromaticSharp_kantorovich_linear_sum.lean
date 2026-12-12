-- Prove2me | Theorems.hex_a8.hex_86.Thm_PEnergyVectorChromaticSharp_kantorovich_linear_sum
-- name    : PEnergyVectorChromaticSharp.kantorovich_linear_sum
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:20:33.850406+00:00
-- url     : https://prove2.me/theorems/a8861e0e-d023-5765-855f-228162df42b9
-- title:
--   Kantorovich linear sum (ARR-2026-0B4GB0TJ28908RN5)
-- statement:
--   Formalized theorem `PEnergyVectorChromaticSharp.kantorovich_linear_sum` from **Sharp p-Energy Lower Bounds for Vector Chromatic Numbers: Universal SRG Krein 3/2 Theorem, Exact Finite-Dimension Barriers (p_c(3)=3/2, p_c(inf)=2), Regular Line-Graph Closure, and Exact All-theta Kantorovich-Specht Interpolation** (`ARR-2026-0B4GB0TJ28908RN5`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/PEnergyVectorChromaticSharp.lean` (`ARR-2026-0B4GB0TJ28908RN5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp p-Energy Lower Bounds for Vector Chromatic Numbers: Universal SRG Krein 3/2 Theorem, Exact Finite-Dimension Barriers (p_c(3)=3/2, p_c(inf)=2), Regular Lin", AIRR.SCIENCE record ARR-2026-0B4GB0TJ28908RN5, https://airr.science/papers/ARR-2026-0B4GB0TJ28908RN5/ (DOI: 10.5281/zenodo.24731747) — lean/PEnergyVectorChromaticSharp.lean#L662-L688

import Definitions.hex_36.hex_f6.Def_PEnergyVectorChromaticSharp_908RN5

open PEnergyVectorChromaticSharp

theorem PEnergyVectorChromaticSharp.kantorovich_linear_sum (smin smax : Int) (hsmin : 0 ≤ smin) (m : Nat) :
    ∀ ss : List Int,
      (∀ s ∈ ss, smin ≤ s ∧ s ≤ smax) ->
      smin * smax * sumPow (2 * m) ss + sumPow (2 * m + 2) ss ≤
        (smin + smax) * sumPow (2 * m + 1) ss := by sorry
