-- Prove2me | Theorems.hex_ba.hex_30.Thm_AirrF39SrgSedentariness_multipartite_diff1_iff_cocktail
-- name    : AirrF39SrgSedentariness.multipartite_diff1_iff_cocktail
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T08:28:41.624456+00:00
-- url     : https://prove2.me/theorems/ba30cd22-d8ff-5cef-ac76-a7dba6b7b07a
-- title:
--   Multipartite diff1 iff cocktail: For complete multipartite `K_{t x m}` (`t >= 2, m >= 2`), `f = t*(m-1)` and `g = t-1`:
-- statement:
--   For complete multipartite `K_{t x m}` (`t >= 2, m >= 2`), `f = t*(m-1)` and `g = t-1`:
--       `f = g + 1` holds iff `m = 2` (cocktail party graphs).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `AirrF39SrgSedentariness.multipartite_diff1_iff_cocktail` from `src/lean/SrgSedentarinessCore.lean` (`ARR-2026-0TA2AHZ1PZ82691G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Classification of Vertex Sedentariness for Strongly Regular Graphs via Monic-Trinomial Algebraic Integers and Exact Spectral Lower Bounds", AIRR.SCIENCE record ARR-2026-0TA2AHZ1PZ82691G, https://airr.science/papers/ARR-2026-0TA2AHZ1PZ82691G/ (DOI: 10.5281/zenodo.24731622) — src/lean/SrgSedentarinessCore.lean#L340-L347

import Definitions.hex_37.hex_29.Def_SrgSedentarinessCore_82691G

open AirrF39SrgSedentariness

theorem AirrF39SrgSedentariness.multipartite_diff1_iff_cocktail (t m : Nat) (ht : t ≥ 2) (hm : m ≥ 2) :
    t * (m - 1) = (t - 1) + 1 ↔ m = 2 := by sorry
