-- Prove2me | Theorems.hex_d4.hex_f1.Thm_Airr_9GB8VE_ElementaryNumberTheoryCore_cauchy_schwarz_2d
-- name    : Airr_9GB8VE.ElementaryNumberTheoryCore.cauchy_schwarz_2d
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T05:52:02.620295+00:00
-- url     : https://prove2.me/theorems/d4f16a77-62a7-5a50-96e2-6caa9dfcfa91
-- title:
--   Cauchy schwarz 2d: ! ### Exact Gauss Circle Lattice Unit-Tile Enclosures (Squared Rational Form)
-- statement:
--   ! ### Exact Gauss Circle Lattice Unit-Tile Enclosures (Squared Rational Form)
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `Airr_9GB8VE.ElementaryNumberTheoryCore.cauchy_schwarz_2d` from `lean/ElementaryNumberTheoryCore.lean` (`ARR-2026-4TDCQEMJQ19GB8VE`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Formally Verified Non-Asymptotic Elementary Number Theory Bounds in Lean 4.36.0 and Exact Rational Arithmetic", AIRR.SCIENCE record ARR-2026-4TDCQEMJQ19GB8VE, https://airr.science/papers/ARR-2026-4TDCQEMJQ19GB8VE/ (DOI: 10.5281/zenodo.24658512) — lean/ElementaryNumberTheoryCore.lean#L2593-L2609

import Definitions.hex_cc.hex_24.Def_ElementaryNumberTheoryCore_9GB8VE

open Airr_9GB8VE.ElementaryNumberTheoryCore Airr_9GB8VE.ElementaryNumberTheoryCore.RatQ Airr_9GB8VE ElementaryNumberTheoryCore RatQ

theorem Airr_9GB8VE.ElementaryNumberTheoryCore.cauchy_schwarz_2d (a b c d : Int) :
    (a * c + b * d) * (a * c + b * d) ≤ (a * a + b * b) * (c * c + d * d) := by sorry
