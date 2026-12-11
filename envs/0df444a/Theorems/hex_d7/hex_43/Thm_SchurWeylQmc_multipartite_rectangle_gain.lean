-- Prove2me | Theorems.hex_d7.hex_43.Thm_SchurWeylQmc_multipartite_rectangle_gain
-- name    : SchurWeylQmc.multipartite_rectangle_gain
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T22:05:51.66904+00:00
-- url     : https://prove2.me/theorems/d743dc21-eb04-57c2-88de-593d067489ac
-- title:
--   Multipartite rectangle gain: Exact balanced `r`-partite rectangle gain on `K_{a^r}` at `d = r`:
-- statement:
--   Exact balanced `r`-partite rectangle gain on `K_{a^r}` at `d = r`:
--       `r * (2*c(a)) - 2*c(a^r) = a * r * (r - 1)`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SchurWeylQmc.multipartite_rectangle_gain` from `lean/SchurWeylQmc.lean` (`ARR-2026-00S7WT4NEK9VE9T0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Schur–Weyl SU(d) Quantum Max-Cut: Aldous Conjugation Duality, Free-Fermion Breakdown, Exact Qutrit Closed Forms, and Littlewood–Richardson Dimensional Plateaus", AIRR.SCIENCE record ARR-2026-00S7WT4NEK9VE9T0, https://airr.science/papers/ARR-2026-00S7WT4NEK9VE9T0/ — lean/SchurWeylQmc.lean#L378-L382

import Definitions.hex_27.hex_b2.Def_SchurWeylQmc_9VE9T0

open SchurWeylQmc

theorem SchurWeylQmc.multipartite_rectangle_gain (a r : Int) :
    r * (a * (a - 1)) - (r * (a * (a - 1)) - a * (r * (r - 1))) = a * r * (r - 1) := by sorry
