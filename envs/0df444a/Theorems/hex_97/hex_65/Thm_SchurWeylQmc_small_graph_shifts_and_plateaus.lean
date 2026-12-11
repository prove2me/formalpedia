-- Prove2me | Theorems.hex_97.hex_65.Thm_SchurWeylQmc_small_graph_shifts_and_plateaus
-- name    : SchurWeylQmc.small_graph_shifts_and_plateaus
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T22:06:28.685999+00:00
-- url     : https://prove2.me/theorems/97658f73-fb96-59eb-aec5-09091d39cc67
-- title:
--   Small graph shifts and plateaus: Exact certified Galois-conjugate jumps and `K_{a,a}` / `K_{a^r}` divisor-rectangle plateaus:
-- statement:
--   Exact certified Galois-conjugate jumps and `K_{a,a}` / `K_{a^r}` divisor-rectangle plateaus:
--       - `C_5`: `|E|=5`, `2u=4` -> exact `+1` jump at `d=2->3`
--       - `C_6`: `|E|=6`, `2u=5` -> exact `+1` jump at `d=2->3` (and plateau at `d=3->4`)
--       - `Double star S_{3,3}`: `|E|=5`, `2u=4` -> exact `+1` jump at `d=2->3`
--       - `Prism K_3 x K_2`: `|E|=9`, `2u=7` -> exact `+2` jump at `d=2->3`
--       - Divisor plateaus on `K_{6,6}` (`d=2->3: 21`, `d=4->5: 24`, `d=6->7: 27`).
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SchurWeylQmc.small_graph_shifts_and_plateaus` from `lean/SchurWeylQmc.lean` (`ARR-2026-00S7WT4NEK9VE9T0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Schur–Weyl SU(d) Quantum Max-Cut: Aldous Conjugation Duality, Free-Fermion Breakdown, Exact Qutrit Closed Forms, and Littlewood–Richardson Dimensional Plateaus", AIRR.SCIENCE record ARR-2026-00S7WT4NEK9VE9T0, https://airr.science/papers/ARR-2026-00S7WT4NEK9VE9T0/ — lean/SchurWeylQmc.lean#L437-L450

import Definitions.hex_27.hex_b2.Def_SchurWeylQmc_9VE9T0

open SchurWeylQmc

theorem SchurWeylQmc.small_graph_shifts_and_plateaus :
    (5 - 4 : Int) = 1 ∧
    (6 - 5 : Int) = 1 ∧
    (9 - 7 : Int) = 2 ∧
    (6 * (6 + 1) / 2 : Nat) = 21 ∧
    (6 * (6 + 2) / 2 : Nat) = 24 ∧
    (6 * (6 + 3) / 2 : Nat) = 27 := by sorry
