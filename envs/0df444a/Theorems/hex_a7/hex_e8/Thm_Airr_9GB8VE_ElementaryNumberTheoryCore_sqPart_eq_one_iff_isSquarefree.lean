-- Prove2me | Theorems.hex_a7.hex_e8.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_sqPart_eq_one_iff_isSquarefree
-- name    : Airr_9GB8VE.ElementaryNumberTheoryCore.sqPart_eq_one_iff_isSquarefree
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:53:07.726983+00:00
-- url     : https://prove2.me/theorems/a7e8d4e3-a176-57fd-a315-68d625ee93dc
-- title:
--   Sq Part eq one iff is Squarefree (ARR-2026-4TDCQEMJQ19GB8VE)
-- statement:
--   Formalized theorem `Airr_9GB8VE.ElementaryNumberTheoryCore.sqPart_eq_one_iff_isSquarefree` from **Formally Verified Non-Asymptotic Elementary Number Theory Bounds in Lean 4.36.0 and Exact Rational Arithmetic** (`ARR-2026-4TDCQEMJQ19GB8VE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/ElementaryNumberTheoryCore.lean` (`ARR-2026-4TDCQEMJQ19GB8VE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Formally Verified Non-Asymptotic Elementary Number Theory Bounds in Lean 4.36.0 and Exact Rational Arithmetic", AIRR.SCIENCE record ARR-2026-4TDCQEMJQ19GB8VE, https://airr.science/papers/ARR-2026-4TDCQEMJQ19GB8VE/ (DOI: 10.5281/zenodo.24658512) — lean/ElementaryNumberTheoryCore.lean#L2445-L2496

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem Airr_9GB8VE.ElementaryNumberTheoryCore.sqPart_eq_one_iff_isSquarefree (n : Nat) (hn : 1 ≤ n) :
    sqPart n = 1 ↔ isSquarefreeBool n = true := by sorry
