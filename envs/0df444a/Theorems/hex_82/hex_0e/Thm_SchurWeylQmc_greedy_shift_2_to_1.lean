-- Prove2me | Theorems.hex_82.hex_0e.Thm_SchurWeylQmc_greedy_shift_2_to_1
-- name    : SchurWeylQmc.greedy_shift_2_to_1
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T22:04:26.360536+00:00
-- url     : https://prove2.me/theorems/820ec57a-4a25-5ba8-8718-3ac2750a69d5
-- title:
--   Greedy shift 2 to 1: Greedy transfer step 3: shifting `t >= 0` from row 2 to row 1
-- statement:
--   Greedy transfer step 3: shifting `t >= 0` from row 2 to row 1
--       strictly increases `2*c(m)` by `2*t*(m1 - m2 + t + 1) >= 0`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SchurWeylQmc.greedy_shift_2_to_1` from `lean/SchurWeylQmc.lean` (`ARR-2026-00S7WT4NEK9VE9T0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Schur–Weyl SU(d) Quantum Max-Cut: Aldous Conjugation Duality, Free-Fermion Breakdown, Exact Qutrit Closed Forms, and Littlewood–Richardson Dimensional Plateaus", AIRR.SCIENCE record ARR-2026-00S7WT4NEK9VE9T0, https://airr.science/papers/ARR-2026-00S7WT4NEK9VE9T0/ — lean/SchurWeylQmc.lean#L59-L68

import Definitions.hex_27.hex_b2.Def_SchurWeylQmc_9VE9T0

open SchurWeylQmc

theorem SchurWeylQmc.greedy_shift_2_to_1 (m1 m2 m3 t : Int) (hm : m1 ≥ m2) (ht : 0 ≤ t) :
    c2_3 m1 m2 m3 ≤ c2_3 (m1 + t) (m2 - t) m3 := by sorry
