-- Prove2me | Theorems.hex_76.hex_fa.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_sum1ToInt_neg
-- name    : Airr_9GB8VE.ElementaryNumberTheoryCore.sum1ToInt_neg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:50:46.455107+00:00
-- url     : https://prove2.me/theorems/76fa7f5d-4987-5424-8e96-0c71698fcdf2
-- title:
--   Sum1 To Int neg (ARR-2026-4TDCQEMJQ19GB8VE)
-- statement:
--   Formalized theorem `Airr_9GB8VE.ElementaryNumberTheoryCore.sum1ToInt_neg` from **Formally Verified Non-Asymptotic Elementary Number Theory Bounds in Lean 4.36.0 and Exact Rational Arithmetic** (`ARR-2026-4TDCQEMJQ19GB8VE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/ElementaryNumberTheoryCore.lean` (`ARR-2026-4TDCQEMJQ19GB8VE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Formally Verified Non-Asymptotic Elementary Number Theory Bounds in Lean 4.36.0 and Exact Rational Arithmetic", AIRR.SCIENCE record ARR-2026-4TDCQEMJQ19GB8VE, https://airr.science/papers/ARR-2026-4TDCQEMJQ19GB8VE/ (DOI: 10.5281/zenodo.24658512) — lean/ElementaryNumberTheoryCore.lean#L2076-L2083

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem Airr_9GB8VE.ElementaryNumberTheoryCore.sum1ToInt_neg (f : Nat → Int) (n : Nat) :
    sum1ToInt (fun k => -(f k)) n = -(sum1ToInt f n) := by sorry
