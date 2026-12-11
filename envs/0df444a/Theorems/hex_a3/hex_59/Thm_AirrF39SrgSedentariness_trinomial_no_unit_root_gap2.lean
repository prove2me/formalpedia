-- Prove2me | Theorems.hex_a3.hex_59.Thm_AirrF39SrgSedentariness_trinomial_no_unit_root_gap2
-- name    : AirrF39SrgSedentariness.trinomial_no_unit_root_gap2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T08:30:38.574603+00:00
-- url     : https://prove2.me/theorems/a35991ae-b760-5142-969b-eed14871e024
-- title:
--   Trinomial no unit root gap2: For `|f - g| >= 2` or `f = g >= 2`, neither `A = -2` nor `A = -1` holds
-- statement:
--   For `|f - g| >= 2` or `f = g >= 2`, neither `A = -2` nor `A = -1` holds.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `AirrF39SrgSedentariness.trinomial_no_unit_root_gap2` from `src/lean/SrgSedentarinessCore.lean` (`ARR-2026-0TA2AHZ1PZ82691G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Classification of Vertex Sedentariness for Strongly Regular Graphs via Monic-Trinomial Algebraic Integers and Exact Spectral Lower Bounds", AIRR.SCIENCE record ARR-2026-0TA2AHZ1PZ82691G, https://airr.science/papers/ARR-2026-0TA2AHZ1PZ82691G/ (DOI: 10.5281/zenodo.24731622) — src/lean/SrgSedentarinessCore.lean#L148-L156

import Definitions.hex_37.hex_29.Def_SrgSedentarinessCore_82691G

open AirrF39SrgSedentariness

theorem AirrF39SrgSedentariness.trinomial_no_unit_root_gap2 (f g : Nat) (hf : f ≥ 1) (hg : g ≥ 1)
    (hgap : f ≥ g + 2 ∨ g ≥ f + 2 ∨ (f = g ∧ f ≥ 2)) :
    f * f + g * g ≠ 2 * f * g + 1 ∧ f * f + g * g ≠ f * g + 1 := by sorry
