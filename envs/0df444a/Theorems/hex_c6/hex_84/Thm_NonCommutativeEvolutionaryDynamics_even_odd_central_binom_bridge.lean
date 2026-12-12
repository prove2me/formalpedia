-- Prove2me | Theorems.hex_c6.hex_84.Thm_NonCommutativeEvolutionaryDynamics_even_odd_central_binom_bridge
-- name    : NonCommutativeEvolutionaryDynamics.even_odd_central_binom_bridge
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:43:27.855691+00:00
-- url     : https://prove2.me/theorems/c6848deb-1106-5018-912a-7ec2e49dd87d
-- title:
--   Even odd central binom bridge: Theorem 22: Even-Odd Central-Binomial Bridge: C(2m, m) = 2 * C(2m - 1, m - 1) for all m >= 1
-- statement:
--   Theorem 22: Even-Odd Central-Binomial Bridge: C(2m, m) = 2 * C(2m - 1, m - 1) for all m >= 1.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonCommutativeEvolutionaryDynamics.even_odd_central_binom_bridge` from `lean/NonCommutativeEvolutionaryDynamics.lean` (`ARR-2026-31HZQD7CW79MQ8ES`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Evolutionary Dynamics: Exact Quantum Price-Fisher Uncertainty Bounds, Even-Odd Catalan Parity Dichotomy, and the Re-Entrant Decoherence Death Va", AIRR.SCIENCE record ARR-2026-31HZQD7CW79MQ8ES, https://airr.science/papers/ARR-2026-31HZQD7CW79MQ8ES/ — lean/NonCommutativeEvolutionaryDynamics.lean#L679-L694

import Definitions.hex_d8.hex_b1.Def_NonCommutativeEvolutionaryDynamics_9MQ8ES

open NonCommutativeEvolutionaryDynamics

theorem NonCommutativeEvolutionaryDynamics.even_odd_central_binom_bridge (m : Nat) (hm : 1 ≤ m) :
    binom (2 * m) m = 2 * binom (2 * m - 1) (m - 1) := by sorry
