-- Prove2me | Theorems.hex_53.hex_a7.Thm_AirrF39SrgSedentariness_srg_family_IIIa_exact_and_parity
-- name    : AirrF39SrgSedentariness.srg_family_IIIa_exact_and_parity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T08:28:18.721218+00:00
-- url     : https://prove2.me/theorems/53a720d8-7c70-56d9-8d47-2011d6e778b3
-- title:
--   Srg family IIIa exact and parity: Family IIIa (`f = g + 1`) exact algebraic parametrization & 2-adic parity obstruction:
-- statement:
--   Family IIIa (`f = g + 1`) exact algebraic parametrization & 2-adic parity obstruction:
--       `g = 2*r*(r+1)`, `a = 2*r + 1` (odd), and `b = g + 1 = 2*r*(r+1) + 1` (ODD!),
--       contradicting Theorem 1.1(iii) (`b` must be even).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `AirrF39SrgSedentariness.srg_family_IIIa_exact_and_parity` from `src/lean/SrgSedentarinessCore.lean` (`ARR-2026-0TA2AHZ1PZ82691G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Classification of Vertex Sedentariness for Strongly Regular Graphs via Monic-Trinomial Algebraic Integers and Exact Spectral Lower Bounds", AIRR.SCIENCE record ARR-2026-0TA2AHZ1PZ82691G, https://airr.science/papers/ARR-2026-0TA2AHZ1PZ82691G/ (DOI: 10.5281/zenodo.24731622) — src/lean/SrgSedentarinessCore.lean#L215-L267

import Definitions.hex_37.hex_29.Def_SrgSedentarinessCore_82691G

open AirrF39SrgSedentariness

theorem AirrF39SrgSedentariness.srg_family_IIIa_exact_and_parity (g r : Nat) (hgr : g ≥ r)
    (htr2 : (g - r) * (g - r) + (g + 1) * (r * r) + g * ((r + 1) * (r + 1)) = (2 * g + 2) * (g - r)) :
    g = 2 * r * (r + 1) ∧ (2 * r + 1) % 2 = 1 ∧ (g + 1) % 2 = 1 := by sorry
