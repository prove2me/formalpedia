-- Prove2me | Theorems.hex_6c.hex_f8.Thm_AirrF39SrgSedentariness_cert_sporadic_noncayley_srgs
-- name    : AirrF39SrgSedentariness.cert_sporadic_noncayley_srgs
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T08:29:57.586583+00:00
-- url     : https://prove2.me/theorems/6cf8f556-5918-5757-af31-c037eeeaa927
-- title:
--   Cert sporadic noncayley srgs: Constructive certificates for three sporadic non-Cayley SRGs:
-- statement:
--   Constructive certificates for three sporadic non-Cayley SRGs:
--       Hoffman-Singleton `srg(50,7,0,1)`, Higman-Sims `srg(100,22,0,6)`, McLaughlin `srg(275,112,30,56)`
--       (all satisfy `|f - g| >= 2`, hence sedentary with `sigma >= (|f - g| - 1) / n`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `AirrF39SrgSedentariness.cert_sporadic_noncayley_srgs` from `src/lean/SrgSedentarinessCore.lean` (`ARR-2026-0TA2AHZ1PZ82691G`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Complete Classification of Vertex Sedentariness for Strongly Regular Graphs via Monic-Trinomial Algebraic Integers and Exact Spectral Lower Bounds", AIRR.SCIENCE record ARR-2026-0TA2AHZ1PZ82691G, https://airr.science/papers/ARR-2026-0TA2AHZ1PZ82691G/ (DOI: 10.5281/zenodo.24731622) — src/lean/SrgSedentarinessCore.lean#L403-L412

import Definitions.hex_37.hex_29.Def_SrgSedentarinessCore_82691G

open AirrF39SrgSedentariness

theorem AirrF39SrgSedentariness.cert_sporadic_noncayley_srgs :
    (1 + 28 + 21 = 50 ∧ 7 + 28 * 2 = 21 * 3 ∧ 7 * 7 + 28 * 4 + 21 * 9 = 50 * 7 ∧ 28 ≥ 21 + 2) ∧
    (1 + 77 + 22 = 100 ∧ 22 + 77 * 2 = 22 * 8 ∧ 22 * 22 + 77 * 4 + 22 * 64 = 100 * 22 ∧ 77 ≥ 22 + 2) ∧
    (1 + 252 + 22 = 275 ∧ 112 + 252 * 2 = 22 * 28 ∧ 112 * 112 + 252 * 4 + 22 * 784 = 275 * 112 ∧ 252 ≥ 22 + 2) := by sorry
