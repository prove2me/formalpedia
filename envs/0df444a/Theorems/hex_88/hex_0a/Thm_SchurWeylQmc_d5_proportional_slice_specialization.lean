-- Prove2me | Theorems.hex_88.hex_0a.Thm_SchurWeylQmc_d5_proportional_slice_specialization
-- name    : SchurWeylQmc.d5_proportional_slice_specialization
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T22:06:16.216691+00:00
-- url     : https://prove2.me/theorems/880a729e-a7fe-59f7-ac0e-b6a0e9dec4c3
-- title:
--   D5 proportional slice specialization: Proportional slice specialization `m = 2*x, t = x` (`a = 5*x`):
-- statement:
--   Proportional slice specialization `m = 2*x, t = x` (`a = 5*x`):
--       `2*c(2x, 2x, x) - c((2x)^5) = -x^2 + 12*x`, beating `10*x` only at `x = 1`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SchurWeylQmc.d5_proportional_slice_specialization` from `lean/SchurWeylQmc.lean` (`ARR-2026-00S7WT4NEK9VE9T0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Schur–Weyl SU(d) Quantum Max-Cut: Aldous Conjugation Duality, Free-Fermion Breakdown, Exact Qutrit Closed Forms, and Littlewood–Richardson Dimensional Plateaus", AIRR.SCIENCE record ARR-2026-00S7WT4NEK9VE9T0, https://airr.science/papers/ARR-2026-00S7WT4NEK9VE9T0/ — lean/SchurWeylQmc.lean#L420-L425

import Definitions.hex_27.hex_b2.Def_SchurWeylQmc_9VE9T0

open SchurWeylQmc

theorem SchurWeylQmc.d5_proportional_slice_specialization (x : Int) :
    let a := 2 * (2 * x) + x
    2 * a + x * (2 - x) = -x * x + 12 * x := by sorry
