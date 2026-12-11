-- Prove2me | Theorems.hex_69.hex_91.Thm_AirrF39SrgSedentariness_trinomial_case_A_neg2
-- name    : AirrF39SrgSedentariness.trinomial_case_A_neg2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T08:30:20.287058+00:00
-- url     : https://prove2.me/theorems/69916581-aaab-5c96-a076-f663c52c20a9
-- title:
--   Trinomial case A neg2: Exact integer classification of `A = (1 - f^2 - g^2) / (f * g) = -2`:
-- statement:
--   Exact integer classification of `A = (1 - f^2 - g^2) / (f * g) = -2`:
--       `f^2 + g^2 = 2 * f * g + 1` holds iff `f = g + 1` or `g = f + 1`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `AirrF39SrgSedentariness.trinomial_case_A_neg2` from `src/lean/SrgSedentarinessCore.lean` (`ARR-2026-0TA2AHZ1PZ82691G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Classification of Vertex Sedentariness for Strongly Regular Graphs via Monic-Trinomial Algebraic Integers and Exact Spectral Lower Bounds", AIRR.SCIENCE record ARR-2026-0TA2AHZ1PZ82691G, https://airr.science/papers/ARR-2026-0TA2AHZ1PZ82691G/ (DOI: 10.5281/zenodo.24731622) — src/lean/SrgSedentarinessCore.lean#L72-L117

import Definitions.hex_37.hex_29.Def_SrgSedentarinessCore_82691G

open AirrF39SrgSedentariness

theorem AirrF39SrgSedentariness.trinomial_case_A_neg2 (f g : Nat) :
    f * f + g * g = 2 * f * g + 1 ↔ f = g + 1 ∨ g = f + 1 := by sorry
