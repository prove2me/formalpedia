-- Prove2me | Theorems.hex_84.hex_1a.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_sqPart_dvd_iff
-- name    : Airr_9GB8VE.ElementaryNumberTheoryCore.sqPart_dvd_iff
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:53:02.363373+00:00
-- url     : https://prove2.me/theorems/841a30f0-4fc0-5c2b-89c5-491fd52e45f7
-- title:
--   Sq Part dvd iff (ARR-2026-4TDCQEMJQ19GB8VE)
-- statement:
--   Formalized theorem `Airr_9GB8VE.ElementaryNumberTheoryCore.sqPart_dvd_iff` from **Formally Verified Non-Asymptotic Elementary Number Theory Bounds in Lean 4.36.0 and Exact Rational Arithmetic** (`ARR-2026-4TDCQEMJQ19GB8VE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/ElementaryNumberTheoryCore.lean` (`ARR-2026-4TDCQEMJQ19GB8VE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Formally Verified Non-Asymptotic Elementary Number Theory Bounds in Lean 4.36.0 and Exact Rational Arithmetic", AIRR.SCIENCE record ARR-2026-4TDCQEMJQ19GB8VE, https://airr.science/papers/ARR-2026-4TDCQEMJQ19GB8VE/ (DOI: 10.5281/zenodo.24658512) — lean/ElementaryNumberTheoryCore.lean#L2337-L2443

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem Airr_9GB8VE.ElementaryNumberTheoryCore.sqPart_dvd_iff (n : Nat) (hn : 1 ≤ n) :
    ∀ d, d * d ∣ n ↔ d ∣ sqPart n := by sorry
