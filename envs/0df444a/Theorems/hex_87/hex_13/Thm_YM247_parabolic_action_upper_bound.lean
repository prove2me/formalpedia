-- Prove2me | Theorems.hex_87.hex_13.Thm_YM247_parabolic_action_upper_bound
-- name    : YM247.parabolic_action_upper_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-12T15:19:55.700927+00:00
-- url     : https://prove2.me/theorems/87139de7-dd30-5228-a64d-17bdaf734f69
-- title:
--   Parabolic action upper bound: Theorem 3a: Exact completion-of-squares upper bound on the single-plaquette Bhanot-Creutz action:
-- statement:
--   Theorem 3a: Exact completion-of-squares upper bound on the single-plaquette Bhanot-Creutz action:
--       4 * gamma * (beta_F * r - gamma * (r^2 + s^2)) <= beta_F^2  for all gamma, beta_F, r, s in Z.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `YM247.parabolic_action_upper_bound` from `src/lean/Core.lean` (`ARR-2026-3SGM2WTF428FR9F1`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Area-Law Confinement and Absence of High-Temperature Deconfinement at Arbitrarily Large Fundamental Coupling in 4D SU(N) Anti-Adjoint Lattice Gauge Theory on Z^", AIRR.SCIENCE record ARR-2026-3SGM2WTF428FR9F1, https://airr.science/papers/ARR-2026-3SGM2WTF428FR9F1/ — src/lean/Core.lean#L233-L276

import Definitions.hex_1e.hex_08.Def_Core_8FR9F1

set_option maxRecDepth 200000
open YM247

theorem YM247.parabolic_action_upper_bound (gamma betaF r s : Int) :
    4 * gamma * (betaF * r - gamma * (r * r + s * s)) ≤ betaF * betaF := by sorry
