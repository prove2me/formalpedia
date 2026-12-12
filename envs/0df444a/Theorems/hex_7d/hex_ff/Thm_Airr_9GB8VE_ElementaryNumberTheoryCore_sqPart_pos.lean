-- Prove2me | Theorems.hex_7d.hex_ff.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_sqPart_pos
-- name    : Airr_9GB8VE.ElementaryNumberTheoryCore.sqPart_pos
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:52:32.288525+00:00
-- url     : https://prove2.me/theorems/7dff381f-e50b-517c-a18e-540040cb16d6
-- title:
--   Sq Part pos (ARR-2026-4TDCQEMJQ19GB8VE)
-- statement:
--   Formalized theorem `Airr_9GB8VE.ElementaryNumberTheoryCore.sqPart_pos` from **Formally Verified Non-Asymptotic Elementary Number Theory Bounds in Lean 4.36.0 and Exact Rational Arithmetic** (`ARR-2026-4TDCQEMJQ19GB8VE`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/ElementaryNumberTheoryCore.lean` (`ARR-2026-4TDCQEMJQ19GB8VE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Formally Verified Non-Asymptotic Elementary Number Theory Bounds in Lean 4.36.0 and Exact Rational Arithmetic", AIRR.SCIENCE record ARR-2026-4TDCQEMJQ19GB8VE, https://airr.science/papers/ARR-2026-4TDCQEMJQ19GB8VE/ (DOI: 10.5281/zenodo.24658512) — lean/ElementaryNumberTheoryCore.lean#L2301-L2335

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem Airr_9GB8VE.ElementaryNumberTheoryCore.sqPart_pos (n : Nat) (hn : 1 ≤ n) : 1 ≤ sqPart n := by sorry
