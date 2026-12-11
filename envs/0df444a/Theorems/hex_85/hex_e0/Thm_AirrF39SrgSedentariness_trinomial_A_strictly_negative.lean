-- Prove2me | Theorems.hex_85.hex_e0.Thm_AirrF39SrgSedentariness_trinomial_A_strictly_negative
-- name    : AirrF39SrgSedentariness.trinomial_A_strictly_negative
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T08:28:04.252862+00:00
-- url     : https://prove2.me/theorems/85e0693d-f237-5cb1-96ca-7a9b83563a89
-- title:
--   Trinomial A strictly negative: For `f, g >= 1`, `f^2 + g^2 >= 2 > 1`, so `A = (1 - f^2 - g^2)/(fg) < 0`
-- statement:
--   For `f, g >= 1`, `f^2 + g^2 >= 2 > 1`, so `A = (1 - f^2 - g^2)/(fg) < 0`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `AirrF39SrgSedentariness.trinomial_A_strictly_negative` from `src/lean/SrgSedentarinessCore.lean` (`ARR-2026-0TA2AHZ1PZ82691G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Classification of Vertex Sedentariness for Strongly Regular Graphs via Monic-Trinomial Algebraic Integers and Exact Spectral Lower Bounds", AIRR.SCIENCE record ARR-2026-0TA2AHZ1PZ82691G, https://airr.science/papers/ARR-2026-0TA2AHZ1PZ82691G/ (DOI: 10.5281/zenodo.24731622) — src/lean/SrgSedentarinessCore.lean#L141-L146

import Definitions.hex_37.hex_29.Def_SrgSedentarinessCore_82691G

open AirrF39SrgSedentariness

theorem AirrF39SrgSedentariness.trinomial_A_strictly_negative (f g : Nat) (hf : f ≥ 1) (hg : g ≥ 1) :
    f * f + g * g ≥ 2 := by sorry
