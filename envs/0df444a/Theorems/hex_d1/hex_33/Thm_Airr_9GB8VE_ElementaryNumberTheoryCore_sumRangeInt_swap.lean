-- Prove2me | Theorems.hex_d1.hex_33.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_sumRangeInt_swap
-- name    : Airr_9GB8VE.ElementaryNumberTheoryCore.sumRangeInt_swap
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:51:21.587673+00:00
-- url     : https://prove2.me/theorems/d1331157-8b8c-5f8f-be6a-01f94b265013
-- title:
--   Sum Range Int swap (ARR-2026-4TDCQEMJQ19GB8VE)
-- statement:
--   Formalized theorem `Airr_9GB8VE.ElementaryNumberTheoryCore.sumRangeInt_swap` from **Formally Verified Non-Asymptotic Elementary Number Theory Bounds in Lean 4.36.0 and Exact Rational Arithmetic** (`ARR-2026-4TDCQEMJQ19GB8VE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/ElementaryNumberTheoryCore.lean` (`ARR-2026-4TDCQEMJQ19GB8VE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Formally Verified Non-Asymptotic Elementary Number Theory Bounds in Lean 4.36.0 and Exact Rational Arithmetic", AIRR.SCIENCE record ARR-2026-4TDCQEMJQ19GB8VE, https://airr.science/papers/ARR-2026-4TDCQEMJQ19GB8VE/ (DOI: 10.5281/zenodo.24658512) — lean/ElementaryNumberTheoryCore.lean#L219-L228

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem Airr_9GB8VE.ElementaryNumberTheoryCore.sumRangeInt_swap (f : Nat → Nat → Int) (m n : Nat) :
    sumRangeInt (fun i => sumRangeInt (fun j => f i j) n) m =
    sumRangeInt (fun j => sumRangeInt (fun i => f i j) m) n := by sorry
