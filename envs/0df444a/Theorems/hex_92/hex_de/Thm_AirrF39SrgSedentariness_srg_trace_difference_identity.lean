-- Prove2me | Theorems.hex_92.hex_de.Thm_AirrF39SrgSedentariness_srg_trace_difference_identity
-- name    : AirrF39SrgSedentariness.srg_trace_difference_identity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T08:28:13.412099+00:00
-- url     : https://prove2.me/theorems/92dee452-fe12-5273-ba67-b40a728ae7af
-- title:
--   Srg trace difference identity: Exact spectral trace identity: from `f + g = n - 1` and `f * r + g * s = -k`,
-- statement:
--   Exact spectral trace identity: from `f + g = n - 1` and `f * r + g * s = -k`,
--       `(n - 1) * (r + s) + (f - g) * (r - s) = -(2 * k)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `AirrF39SrgSedentariness.srg_trace_difference_identity` from `src/lean/SrgSedentarinessCore.lean` (`ARR-2026-0TA2AHZ1PZ82691G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Classification of Vertex Sedentariness for Strongly Regular Graphs via Monic-Trinomial Algebraic Integers and Exact Spectral Lower Bounds", AIRR.SCIENCE record ARR-2026-0TA2AHZ1PZ82691G, https://airr.science/papers/ARR-2026-0TA2AHZ1PZ82691G/ (DOI: 10.5281/zenodo.24731622) — src/lean/SrgSedentarinessCore.lean#L160-L169

import Definitions.hex_37.hex_29.Def_SrgSedentarinessCore_82691G

open AirrF39SrgSedentariness

theorem AirrF39SrgSedentariness.srg_trace_difference_identity (n k f g r s : Int)
    (hsum : f + g = n - 1) (htr : f * r + g * s = -k) :
    (n - 1) * (r + s) + (f - g) * (r - s) = -(2 * k) := by sorry
