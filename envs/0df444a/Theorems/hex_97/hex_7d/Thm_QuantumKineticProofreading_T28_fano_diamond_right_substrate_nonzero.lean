-- Prove2me | Theorems.hex_97.hex_7d.Thm_QuantumKineticProofreading_T28_fano_diamond_right_substrate_nonzero
-- name    : QuantumKineticProofreading.T28_fano_diamond_right_substrate_nonzero
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T08:33:22.381309+00:00
-- url     : https://prove2.me/theorems/977d1b9c-417e-584f-be10-92ff2b7a3ddc
-- title:
--   T28 fano diamond right substrate nonzero: T28: Strict positivity of the right-substrate catalytic population in the Fano diamond:
-- statement:
--   T28: Strict positivity of the right-substrate catalytic population in the Fano diamond:
--       Whenever ga != gb and w > 0, ga > 0, gb > 0, we have p_3^(R) > 0 strictly.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `QuantumKineticProofreading.T28_fano_diamond_right_substrate_nonzero` from `lean/QuantumKineticProofreading.lean` (`ARR-2026-5XW1JR6MZP9X98SA`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Commutative Quantum Kinetic Proofreading: Universal f^(2N+1) Zeno-Hopfield Exponent Doubling, Exact Speed-Accuracy-Dissipation Pareto Dominance, Re-Entrant ", AIRR.SCIENCE record ARR-2026-5XW1JR6MZP9X98SA, https://airr.science/papers/ARR-2026-5XW1JR6MZP9X98SA/ — lean/QuantumKineticProofreading.lean#L955-L981

import Definitions.hex_0e.hex_4a.Def_QuantumKineticProofreading_9X98SA

open QuantumKineticProofreading

theorem QuantumKineticProofreading.T28_fano_diamond_right_substrate_nonzero (ga gb w : Int)
    (hga : 0 < ga) (hgb : 0 < gb) (hw : 0 < w) (hne : ga ≠ gb) :
    0 < fanoDiamondNum ga gb w := by sorry
