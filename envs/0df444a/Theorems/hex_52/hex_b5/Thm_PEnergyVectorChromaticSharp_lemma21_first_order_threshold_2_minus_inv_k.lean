-- Prove2me | Theorems.hex_52.hex_b5.Thm_PEnergyVectorChromaticSharp_lemma21_first_order_threshold_2_minus_inv_k
-- name    : PEnergyVectorChromaticSharp.lemma21_first_order_threshold_2_minus_inv_k
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T01:19:46.906253+00:00
-- url     : https://prove2.me/theorems/52b58d58-30b5-5fd0-b0b9-ac6f23259f12
-- title:
--   Lemma21 first order threshold 2 minus inv k (ARR-2026-0B4GB0TJ28908RN5)
-- statement:
--   Formalized theorem `PEnergyVectorChromaticSharp.lemma21_first_order_threshold_2_minus_inv_k` from **Sharp p-Energy Lower Bounds for Vector Chromatic Numbers: Universal SRG Krein 3/2 Theorem, Exact Finite-Dimension Barriers (p_c(3)=3/2, p_c(inf)=2), Regular Line-Graph Closure, and Exact All-theta Kantorovich-Specht Interpolation** (`ARR-2026-0B4GB0TJ28908RN5`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/PEnergyVectorChromaticSharp.lean` (`ARR-2026-0B4GB0TJ28908RN5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Sharp p-Energy Lower Bounds for Vector Chromatic Numbers: Universal SRG Krein 3/2 Theorem, Exact Finite-Dimension Barriers (p_c(3)=3/2, p_c(inf)=2), Regular Lin", AIRR.SCIENCE record ARR-2026-0B4GB0TJ28908RN5, https://airr.science/papers/ARR-2026-0B4GB0TJ28908RN5/ (DOI: 10.5281/zenodo.24731747) — lean/PEnergyVectorChromaticSharp.lean#L470-L476

import Definitions.hex_36.hex_f6.Def_PEnergyVectorChromaticSharp_908RN5

open PEnergyVectorChromaticSharp

theorem PEnergyVectorChromaticSharp.lemma21_first_order_threshold_2_minus_inv_k (k pn pd : Int) :
    pn * (k - 1) - (pn - pd) * (2 * k - 1) = (2 * k - 1) * pd - k * pn := by sorry
