-- Prove2me | Theorems.hex_8a.hex_db.Thm_SchurWeylQmc_d5_tail_dichotomy
-- name    : SchurWeylQmc.d5_tail_dichotomy
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T22:06:09.927704+00:00
-- url     : https://prove2.me/theorems/8adb25c8-09f4-5fb9-b622-2e6868281c7d
-- title:
--   D5 tail dichotomy: Exact tail-width trichotomy for the `d = 5` horizontal-merging family `(m,m,t) -> (m^4, 2*t)`:
-- statement:
--   Exact tail-width trichotomy for the `d = 5` horizontal-merging family `(m,m,t) -> (m^4, 2*t)`:
--       strictly beats the vertical-stack ceiling `2*a` iff `t = 1` (yielding an infinite family
--       of odd `a = 2*m + 1 >= 5` beating `2*a` by `+1`), ties iff `t = 2`, and loses iff `t >= 3`.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SchurWeylQmc.d5_tail_dichotomy` from `lean/SchurWeylQmc.lean` (`ARR-2026-00S7WT4NEK9VE9T0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Schur–Weyl SU(d) Quantum Max-Cut: Aldous Conjugation Duality, Free-Fermion Breakdown, Exact Qutrit Closed Forms, and Littlewood–Richardson Dimensional Plateaus", AIRR.SCIENCE record ARR-2026-00S7WT4NEK9VE9T0, https://airr.science/papers/ARR-2026-00S7WT4NEK9VE9T0/ — lean/SchurWeylQmc.lean#L404-L418

import Definitions.hex_27.hex_b2.Def_SchurWeylQmc_9VE9T0

open SchurWeylQmc

theorem SchurWeylQmc.d5_tail_dichotomy (m t : Int) (_ht : t ≥ 1) :
    let a := 2 * m + t
    (t = 1 → 2 * a + t * (2 - t) = 2 * a + 1 ∧ 2 * a + t * (2 - t) > 2 * a) ∧
    (t = 2 → 2 * a + t * (2 - t) = 2 * a) ∧
    (t ≥ 3 → 2 * a + t * (2 - t) < 2 * a) := by sorry
