-- Prove2me | Theorems.hex_bf.hex_94.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_isPrimeBool_iff
-- name    : Airr_9GB8VE.ElementaryNumberTheoryCore.isPrimeBool_iff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:51:26.85377+00:00
-- url     : https://prove2.me/theorems/bf94ad11-9854-5187-98d1-7763faa7a5eb
-- title:
--   Is Prime Bool iff (ARR-2026-4TDCQEMJQ19GB8VE)
-- statement:
--   Formalized theorem `Airr_9GB8VE.ElementaryNumberTheoryCore.isPrimeBool_iff` from **Formally Verified Non-Asymptotic Elementary Number Theory Bounds in Lean 4.36.0 and Exact Rational Arithmetic** (`ARR-2026-4TDCQEMJQ19GB8VE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/ElementaryNumberTheoryCore.lean` (`ARR-2026-4TDCQEMJQ19GB8VE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Formally Verified Non-Asymptotic Elementary Number Theory Bounds in Lean 4.36.0 and Exact Rational Arithmetic", AIRR.SCIENCE record ARR-2026-4TDCQEMJQ19GB8VE, https://airr.science/papers/ARR-2026-4TDCQEMJQ19GB8VE/ (DOI: 10.5281/zenodo.24658512) — lean/ElementaryNumberTheoryCore.lean#L494-L536

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem Airr_9GB8VE.ElementaryNumberTheoryCore.isPrimeBool_iff (n : Nat) : isPrimeBool n = true ↔ IsPrime n := by sorry
