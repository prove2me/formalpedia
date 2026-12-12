-- Prove2me | Theorems.hex_a9.hex_4d.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_sum1ToInt_mul_filter
-- name    : Airr_9GB8VE.ElementaryNumberTheoryCore.sum1ToInt_mul_filter
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:51:51.086836+00:00
-- url     : https://prove2.me/theorems/a94d64e8-cd29-5db2-8d0f-09ddbb8f93d9
-- title:
--   Sum1 To Int mul filter (ARR-2026-4TDCQEMJQ19GB8VE)
-- statement:
--   Formalized theorem `Airr_9GB8VE.ElementaryNumberTheoryCore.sum1ToInt_mul_filter` from **Formally Verified Non-Asymptotic Elementary Number Theory Bounds in Lean 4.36.0 and Exact Rational Arithmetic** (`ARR-2026-4TDCQEMJQ19GB8VE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/ElementaryNumberTheoryCore.lean` (`ARR-2026-4TDCQEMJQ19GB8VE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Formally Verified Non-Asymptotic Elementary Number Theory Bounds in Lean 4.36.0 and Exact Rational Arithmetic", AIRR.SCIENCE record ARR-2026-4TDCQEMJQ19GB8VE, https://airr.science/papers/ARR-2026-4TDCQEMJQ19GB8VE/ (DOI: 10.5281/zenodo.24658512) — lean/ElementaryNumberTheoryCore.lean#L2111-L2148

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem Airr_9GB8VE.ElementaryNumberTheoryCore.sum1ToInt_mul_filter (p : Nat) (hp : 1 ≤ p) (f : Nat → Int) (M : Nat) :
    sum1ToInt (fun d => if p ∣ d then f d else 0) (p * M) =
    sum1ToInt (fun k => f (p * k)) M := by sorry
