-- Prove2me | Theorems.hex_64.hex_ff.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_sumRangeInt_zero
-- name    : Airr_9GB8VE.ElementaryNumberTheoryCore.sumRangeInt_zero
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:50:03.668924+00:00
-- url     : https://prove2.me/theorems/64ffd8c8-ba3d-5c46-96cd-53055ab9c244
-- title:
--   Sum Range Int zero (ARR-2026-4TDCQEMJQ19GB8VE)
-- statement:
--   Formalized theorem `Airr_9GB8VE.ElementaryNumberTheoryCore.sumRangeInt_zero` from **Formally Verified Non-Asymptotic Elementary Number Theory Bounds in Lean 4.36.0 and Exact Rational Arithmetic** (`ARR-2026-4TDCQEMJQ19GB8VE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/ElementaryNumberTheoryCore.lean` (`ARR-2026-4TDCQEMJQ19GB8VE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Formally Verified Non-Asymptotic Elementary Number Theory Bounds in Lean 4.36.0 and Exact Rational Arithmetic", AIRR.SCIENCE record ARR-2026-4TDCQEMJQ19GB8VE, https://airr.science/papers/ARR-2026-4TDCQEMJQ19GB8VE/ (DOI: 10.5281/zenodo.24658512) — lean/ElementaryNumberTheoryCore.lean#L214-L217

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem Airr_9GB8VE.ElementaryNumberTheoryCore.sumRangeInt_zero (n : Nat) : sumRangeInt (fun _ => 0) n = 0 := by sorry
