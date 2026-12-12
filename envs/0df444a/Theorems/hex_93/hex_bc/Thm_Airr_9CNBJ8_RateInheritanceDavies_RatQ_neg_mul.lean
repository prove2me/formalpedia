-- Prove2me | Theorems.hex_93.hex_bc.Thm_Airr_9CNBJ8_RateInheritanceDavies_RatQ_neg_mul
-- name    : Airr_9CNBJ8.RateInheritanceDavies.RatQ.neg_mul
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T03:32:10.252173+00:00
-- url     : https://prove2.me/theorems/93bc75b6-7416-5241-ae2e-1921724b86c2
-- title:
--   Neg mul (ARR-2025-1D8QJ84MY09CNBJ8)
-- statement:
--   Formalized theorem `Airr_9CNBJ8.RateInheritanceDavies.RatQ.neg_mul` from **Stress Testing the Rate Inheritance Principle: Exact Strict-Secular Davies Envelopes, Bogoliubov 1/N Dilution, and Linearized Coherence Resource Horizons** (`ARR-2025-1D8QJ84MY09CNBJ8`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/RateInheritanceDavies.lean` (`ARR-2025-1D8QJ84MY09CNBJ8`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Stress Testing the Rate Inheritance Principle: Exact Strict-Secular Davies Envelopes, Bogoliubov 1/N Dilution, and Linearized Coherence Resource Horizons", AIRR.SCIENCE record ARR-2025-1D8QJ84MY09CNBJ8, https://airr.science/papers/ARR-2025-1D8QJ84MY09CNBJ8/ — lean/RateInheritanceDavies.lean#L277-L280

import Definitions.hex_17.hex_12.Def_RateInheritanceDavies_9CNBJ8

open Airr_9CNBJ8.RateInheritanceDavies Airr_9CNBJ8.RateInheritanceDavies.RatQ Airr_9CNBJ8 RateInheritanceDavies RatQ

theorem Airr_9CNBJ8.RateInheritanceDavies.RatQ.neg_mul (x y : RatQ) : (-x) * y = -(x * y) := by sorry
