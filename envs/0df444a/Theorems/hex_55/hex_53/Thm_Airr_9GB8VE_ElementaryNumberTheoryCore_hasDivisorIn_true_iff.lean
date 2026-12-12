-- Prove2me | Theorems.hex_55.hex_53.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_hasDivisorIn_true_iff
-- name    : Airr_9GB8VE.ElementaryNumberTheoryCore.hasDivisorIn_true_iff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:50:11.92173+00:00
-- url     : https://prove2.me/theorems/555385b8-6cc1-5f98-9975-439efc5b081f
-- title:
--   Has Divisor In true iff (ARR-2026-4TDCQEMJQ19GB8VE)
-- statement:
--   Formalized theorem `Airr_9GB8VE.ElementaryNumberTheoryCore.hasDivisorIn_true_iff` from **Formally Verified Non-Asymptotic Elementary Number Theory Bounds in Lean 4.36.0 and Exact Rational Arithmetic** (`ARR-2026-4TDCQEMJQ19GB8VE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/ElementaryNumberTheoryCore.lean` (`ARR-2026-4TDCQEMJQ19GB8VE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Formally Verified Non-Asymptotic Elementary Number Theory Bounds in Lean 4.36.0 and Exact Rational Arithmetic", AIRR.SCIENCE record ARR-2026-4TDCQEMJQ19GB8VE, https://airr.science/papers/ARR-2026-4TDCQEMJQ19GB8VE/ (DOI: 10.5281/zenodo.24658512) — lean/ElementaryNumberTheoryCore.lean#L458-L492

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem Airr_9GB8VE.ElementaryNumberTheoryCore.hasDivisorIn_true_iff (n d fuel : Nat) (hd : 2 ≤ d)
    (hfuel : n < d + fuel) :
    hasDivisorIn n d fuel = true ↔ ∃ k, d ≤ k ∧ k * k ≤ n ∧ k ∣ n := by sorry
