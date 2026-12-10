-- Prove2me | Theorems.hex_7a.hex_b0.Thm_AirrF41BiluLinialAllDegree_am_hm_nat
-- name    : AirrF41BiluLinialAllDegree.am_hm_nat
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T04:13:27.994183+00:00
-- url     : https://prove2.me/theorems/7ab09c27-1d9b-5ee3-bbb1-760d394bd63d
-- title:
--   Am hm nat: Exact AM-HM cleared-denominator inequality over `Nat`: `4 * (a * b) <= (a + b)^2`,
-- statement:
--   Exact AM-HM cleared-denominator inequality over `Nat`: `4 * (a * b) <= (a + b)^2`,
--       with strict inequality `4 * (a * b) < (a + b)^2` whenever `a != b`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `AirrF41BiluLinialAllDegree.am_hm_nat` from `src/lean/BiluLinialAllDegreeCore.lean` (`ARR-2026-70Q0CR79D69E28MD`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Universal Disproof of the Bilu-Linial Signing Conjecture for Every Degree d >= 3 and Arbitrary Girth g >= 3 via Exact Odd-Cycle Green Functions and AM-HM Parabo", AIRR.SCIENCE record ARR-2026-70Q0CR79D69E28MD, https://airr.science/papers/ARR-2026-70Q0CR79D69E28MD/ (DOI: 10.5281/zenodo.24731598) — src/lean/BiluLinialAllDegreeCore.lean#L77-L103

import Definitions.hex_dc.hex_a0.Def_BiluLinialAllDegreeCore_9E28MD

open AirrF41BiluLinialAllDegree

theorem AirrF41BiluLinialAllDegree.am_hm_nat (a b : Nat) :
    4 * (a * b) ≤ (a + b) * (a + b) := by sorry
