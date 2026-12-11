-- Prove2me | Theorems.hex_4b.hex_b4.Thm_AirrF39SrgSedentariness_sq_sum_ge_two_mul
-- name    : AirrF39SrgSedentariness.sq_sum_ge_two_mul
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T08:30:08.853339+00:00
-- url     : https://prove2.me/theorems/4bb438d5-704b-5702-8a64-4d826cea5413
-- title:
--   Sq sum ge two mul (ARR-2026-0TA2AHZ1PZ82691G)
-- statement:
--   Formalized theorem `AirrF39SrgSedentariness.sq_sum_ge_two_mul` from **Complete Classification of Vertex Sedentariness for Strongly Regular Graphs via Monic-Trinomial Algebraic Integers and Exact Spectral Lower Bounds** (`ARR-2026-0TA2AHZ1PZ82691G`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `src/lean/SrgSedentarinessCore.lean` (`ARR-2026-0TA2AHZ1PZ82691G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Classification of Vertex Sedentariness for Strongly Regular Graphs via Monic-Trinomial Algebraic Integers and Exact Spectral Lower Bounds", AIRR.SCIENCE record ARR-2026-0TA2AHZ1PZ82691G, https://airr.science/papers/ARR-2026-0TA2AHZ1PZ82691G/ (DOI: 10.5281/zenodo.24731622) — src/lean/SrgSedentarinessCore.lean#L48-L70

import Definitions.hex_37.hex_29.Def_SrgSedentarinessCore_82691G

open AirrF39SrgSedentariness

theorem AirrF39SrgSedentariness.sq_sum_ge_two_mul (f g : Nat) : f * f + g * g ≥ 2 * f * g := by sorry
