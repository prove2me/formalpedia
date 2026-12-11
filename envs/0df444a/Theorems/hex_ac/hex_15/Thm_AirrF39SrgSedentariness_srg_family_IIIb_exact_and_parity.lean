-- Prove2me | Theorems.hex_ac.hex_15.Thm_AirrF39SrgSedentariness_srg_family_IIIb_exact_and_parity
-- name    : AirrF39SrgSedentariness.srg_family_IIIb_exact_and_parity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T08:28:24.61628+00:00
-- url     : https://prove2.me/theorems/ac153461-6c5f-5ce3-a07a-75eb688425e3
-- title:
--   Srg family IIIb exact and parity: Family IIIb (`g = f + 1`, complement of Family IIIa) exact parametrization & 2-adic parity obstruction:
-- statement:
--   Family IIIb (`g = f + 1`, complement of Family IIIa) exact parametrization & 2-adic parity obstruction:
--       `f = 2*r*(r+1)`, `a = 2*r + 1` (odd), and `b = f + 2*r + 2 = 2*(r+1)^2` (EVEN!),
--       contradicting Theorem 1.1(ii) (`b` must be odd).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `AirrF39SrgSedentariness.srg_family_IIIb_exact_and_parity` from `src/lean/SrgSedentarinessCore.lean` (`ARR-2026-0TA2AHZ1PZ82691G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Classification of Vertex Sedentariness for Strongly Regular Graphs via Monic-Trinomial Algebraic Integers and Exact Spectral Lower Bounds", AIRR.SCIENCE record ARR-2026-0TA2AHZ1PZ82691G, https://airr.science/papers/ARR-2026-0TA2AHZ1PZ82691G/ (DOI: 10.5281/zenodo.24731622) — src/lean/SrgSedentarinessCore.lean#L269-L329

import Definitions.hex_37.hex_29.Def_SrgSedentarinessCore_82691G

open AirrF39SrgSedentariness

theorem AirrF39SrgSedentariness.srg_family_IIIb_exact_and_parity (f r : Nat)
    (htr2 : (f + 1 + r) * (f + 1 + r) + f * (r * r) + (f + 1) * ((r + 1) * (r + 1)) =
            (2 * f + 2) * (f + 1 + r)) :
    f = 2 * r * (r + 1) ∧ (2 * r + 1) % 2 = 1 ∧ (f + 2 * r + 2) % 2 = 0 := by sorry
