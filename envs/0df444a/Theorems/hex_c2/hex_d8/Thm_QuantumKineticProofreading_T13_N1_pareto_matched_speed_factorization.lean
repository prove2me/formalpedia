-- Prove2me | Theorems.hex_c2.hex_d8.Thm_QuantumKineticProofreading_T13_N1_pareto_matched_speed_factorization
-- name    : QuantumKineticProofreading.T13_N1_pareto_matched_speed_factorization
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:31:19.846127+00:00
-- url     : https://prove2.me/theorems/c2d871d6-18d4-5a44-88c0-2327a2591333
-- title:
--   T13 N1 pareto matched speed factorization: T13: Exact Speed-Accuracy-Dissipation Pareto Dominance Identity (arbitrary finite affinity a = r/s):
-- statement:
--   T13: Exact Speed-Accuracy-Dissipation Pareto Dominance Identity (arbitrary finite affinity a = r/s):
--       At matched right-substrate catalytic flux J_P^(R), m_matched = 2*Om^2 / (g + gphi).
--       With A_R = 4*Om^2 + g*(g+gphi), B_cl = 4*Om^2*f + g*(g+gphi), B_Q = 4*Om^2*f^2 + f*g*gphi + g^2:
--       The numerator of (eta_cl(m_matched) - eta_Q) * (B_cl * B_Q * C_R) / (f * A_R) equals
--       2*Om^2 * f * g^2 * (1 - a) * (1 - f) identically!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumKineticProofreading.T13_N1_pareto_matched_speed_factorization` from `lean/QuantumKineticProofreading.lean` (`ARR-2026-5XW1JR6MZP9X98SA`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Kinetic Proofreading: Universal f^(2N+1) Zeno-Hopfield Exponent Doubling, Exact Speed-Accuracy-Dissipation Pareto Dominance, Re-Entrant ", AIRR.SCIENCE record ARR-2026-5XW1JR6MZP9X98SA, https://airr.science/papers/ARR-2026-5XW1JR6MZP9X98SA/ — lean/QuantumKineticProofreading.lean#L368-L442

import Definitions.hex_0e.hex_4a.Def_QuantumKineticProofreading_9X98SA

open QuantumKineticProofreading

theorem QuantumKineticProofreading.T13_N1_pareto_matched_speed_factorization (f Om g gphi a : Int) :
    (2 * (Om * Om) * f * (1 + a) + a * g * (g + gphi)) *
      (4 * (Om * Om) * (f * f) + f * g * gphi + g * g) -
    (2 * (Om * Om) * (f * f) * (1 + a) + a * f * g * gphi + a * (g * g)) *
      (4 * (Om * Om) * f + g * (g + gphi)) =
    2 * (Om * Om) * f * (g * g) * (1 - a) * (1 - f) := by sorry
