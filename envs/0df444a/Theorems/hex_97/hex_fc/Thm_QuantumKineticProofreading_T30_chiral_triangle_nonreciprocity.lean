-- Prove2me | Theorems.hex_97.hex_fc.Thm_QuantumKineticProofreading_T30_chiral_triangle_nonreciprocity
-- name    : QuantumKineticProofreading.T30_chiral_triangle_nonreciprocity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:33:34.643514+00:00
-- url     : https://prove2.me/theorems/97fcff44-d80a-566b-a2f9-830907dd1660
-- title:
--   T30 chiral triangle nonreciprocity: T30: Strict Chiral Non-Reciprocity of the Aharonov-Bohm Triangle (Phi = plus/minus pi/2):
-- statement:
--   T30: Strict Chiral Non-Reciprocity of the Aharonov-Bohm Triangle (Phi = plus/minus pi/2):
--       p_3^+ - p_3^- has exact positive numerator difference 12 * Om^2 * g * t13 > 0.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumKineticProofreading.T30_chiral_triangle_nonreciprocity` from `lean/QuantumKineticProofreading.lean` (`ARR-2026-5XW1JR6MZP9X98SA`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Kinetic Proofreading: Universal f^(2N+1) Zeno-Hopfield Exponent Doubling, Exact Speed-Accuracy-Dissipation Pareto Dominance, Re-Entrant ", AIRR.SCIENCE record ARR-2026-5XW1JR6MZP9X98SA, https://airr.science/papers/ARR-2026-5XW1JR6MZP9X98SA/ — lean/QuantumKineticProofreading.lean#L1002-L1015

import Definitions.hex_0e.hex_4a.Def_QuantumKineticProofreading_9X98SA

open QuantumKineticProofreading

theorem QuantumKineticProofreading.T30_chiral_triangle_nonreciprocity (Om g t13 : Int)
    (hOm : 0 < Om) (hg : 0 < g) (ht : 0 < t13) :
    2 * (3 * (Om * Om * Om * Om) - 3 * (Om * Om) * g * t13 + 2 * (Om * Om) * (t13 * t13) +
         (g * g) * (t13 * t13) + t13 * t13 * t13 * t13) <
    2 * (3 * (Om * Om * Om * Om) + 3 * (Om * Om) * g * t13 + 2 * (Om * Om) * (t13 * t13) +
         (g * g) * (t13 * t13) + t13 * t13 * t13 * t13) := by sorry
