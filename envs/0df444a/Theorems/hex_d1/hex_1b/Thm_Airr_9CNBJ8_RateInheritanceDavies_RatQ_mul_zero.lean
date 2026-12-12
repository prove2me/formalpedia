-- Prove2me | Theorems.hex_d1.hex_1b.Thm_Airr_9CNBJ8_RateInheritanceDavies_RatQ_mul_zero
-- name    : Airr_9CNBJ8.RateInheritanceDavies.RatQ.mul_zero
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T03:32:30.247519+00:00
-- url     : https://prove2.me/theorems/d11b722e-b493-5abc-9ea4-9e20d4dab8bb
-- title:
--   Mul zero (ARR-2025-1D8QJ84MY09CNBJ8)
-- statement:
--   Formalized theorem `Airr_9CNBJ8.RateInheritanceDavies.RatQ.mul_zero` from **Stress Testing the Rate Inheritance Principle: Exact Strict-Secular Davies Envelopes, Bogoliubov 1/N Dilution, and Linearized Coherence Resource Horizons** (`ARR-2025-1D8QJ84MY09CNBJ8`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem from `lean/RateInheritanceDavies.lean` (`ARR-2025-1D8QJ84MY09CNBJ8`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Stress Testing the Rate Inheritance Principle: Exact Strict-Secular Davies Envelopes, Bogoliubov 1/N Dilution, and Linearized Coherence Resource Horizons", AIRR.SCIENCE record ARR-2025-1D8QJ84MY09CNBJ8, https://airr.science/papers/ARR-2025-1D8QJ84MY09CNBJ8/ — lean/RateInheritanceDavies.lean#L276-L276

import Definitions.hex_17.hex_12.Def_RateInheritanceDavies_9CNBJ8

open Airr_9CNBJ8.RateInheritanceDavies Airr_9CNBJ8.RateInheritanceDavies.RatQ Airr_9CNBJ8 RateInheritanceDavies RatQ

theorem Airr_9CNBJ8.RateInheritanceDavies.RatQ.mul_zero (x : RatQ) : x * 0 = 0 := by sorry
