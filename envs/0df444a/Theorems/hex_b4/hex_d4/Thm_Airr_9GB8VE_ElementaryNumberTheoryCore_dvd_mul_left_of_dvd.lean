-- Prove2me | Theorems.hex_b4.hex_d4.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_dvd_mul_left_of_dvd
-- name    : Airr_9GB8VE.ElementaryNumberTheoryCore.dvd_mul_left_of_dvd
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:51:04.096253+00:00
-- url     : https://prove2.me/theorems/b4d4f822-4010-5979-ba95-0eadf9294ab0
-- title:
--   Dvd mul left of dvd (ARR-2026-4TDCQEMJQ19GB8VE)
-- statement:
--   Formalized theorem `Airr_9GB8VE.ElementaryNumberTheoryCore.dvd_mul_left_of_dvd` from **Formally Verified Non-Asymptotic Elementary Number Theory Bounds in Lean 4.36.0 and Exact Rational Arithmetic** (`ARR-2026-4TDCQEMJQ19GB8VE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/ElementaryNumberTheoryCore.lean` (`ARR-2026-4TDCQEMJQ19GB8VE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Formally Verified Non-Asymptotic Elementary Number Theory Bounds in Lean 4.36.0 and Exact Rational Arithmetic", AIRR.SCIENCE record ARR-2026-4TDCQEMJQ19GB8VE, https://airr.science/papers/ARR-2026-4TDCQEMJQ19GB8VE/ (DOI: 10.5281/zenodo.24658512) — lean/ElementaryNumberTheoryCore.lean#L41-L43

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem Airr_9GB8VE.ElementaryNumberTheoryCore.dvd_mul_left_of_dvd {d b : Nat} (h : d ∣ b) (a : Nat) : d ∣ a * b := by sorry
