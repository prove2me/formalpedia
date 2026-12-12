-- Prove2me | Theorems.hex_91.hex_ac.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_sumRangeInt_congr
-- name    : Airr_9GB8VE.ElementaryNumberTheoryCore.sumRangeInt_congr
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:49:45.804464+00:00
-- url     : https://prove2.me/theorems/91ac597f-ba71-523a-8440-ecd97a6f7e1b
-- title:
--   Sum Range Int congr (ARR-2026-4TDCQEMJQ19GB8VE)
-- statement:
--   Formalized theorem `Airr_9GB8VE.ElementaryNumberTheoryCore.sumRangeInt_congr` from **Formally Verified Non-Asymptotic Elementary Number Theory Bounds in Lean 4.36.0 and Exact Rational Arithmetic** (`ARR-2026-4TDCQEMJQ19GB8VE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/ElementaryNumberTheoryCore.lean` (`ARR-2026-4TDCQEMJQ19GB8VE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Formally Verified Non-Asymptotic Elementary Number Theory Bounds in Lean 4.36.0 and Exact Rational Arithmetic", AIRR.SCIENCE record ARR-2026-4TDCQEMJQ19GB8VE, https://airr.science/papers/ARR-2026-4TDCQEMJQ19GB8VE/ (DOI: 10.5281/zenodo.24658512) — lean/ElementaryNumberTheoryCore.lean#L91-L97

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem Airr_9GB8VE.ElementaryNumberTheoryCore.sumRangeInt_congr {f g : Nat → Int} {n : Nat} (h : ∀ k, k < n → f k = g k) :
    sumRangeInt f n = sumRangeInt g n := by sorry
