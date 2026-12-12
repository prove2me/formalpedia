-- Prove2me | Theorems.hex_aa.hex_a0.Thm_NonCommutativeEvolutionaryDynamics_int_sq_nonneg
-- name    : NonCommutativeEvolutionaryDynamics.int_sq_nonneg
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:39:24.264835+00:00
-- url     : https://prove2.me/theorems/aaa0ed8c-c29b-5b10-a96b-1745db482aa9
-- title:
--   Int sq nonneg: Constructive non-negativity of integer squares (uses decidable `Int.le`, zero `Classical.choice`)
-- statement:
--   Constructive non-negativity of integer squares (uses decidable `Int.le`, zero `Classical.choice`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `NonCommutativeEvolutionaryDynamics.int_sq_nonneg` from `lean/NonCommutativeEvolutionaryDynamics.lean` (`ARR-2026-31HZQD7CW79MQ8ES`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Evolutionary Dynamics: Exact Quantum Price-Fisher Uncertainty Bounds, Even-Odd Catalan Parity Dichotomy, and the Re-Entrant Decoherence Death Va", AIRR.SCIENCE record ARR-2026-31HZQD7CW79MQ8ES, https://airr.science/papers/ARR-2026-31HZQD7CW79MQ8ES/ — lean/NonCommutativeEvolutionaryDynamics.lean#L16-L22

import Definitions.hex_d8.hex_b1.Def_NonCommutativeEvolutionaryDynamics_9MQ8ES

open NonCommutativeEvolutionaryDynamics

theorem NonCommutativeEvolutionaryDynamics.int_sq_nonneg (a : Int) : 0 ≤ a * a := by sorry
