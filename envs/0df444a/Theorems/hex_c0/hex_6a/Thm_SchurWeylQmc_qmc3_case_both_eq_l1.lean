-- Prove2me | Theorems.hex_c0.hex_6a.Thm_SchurWeylQmc_qmc3_case_both_eq_l1
-- name    : SchurWeylQmc.qmc3_case_both_eq_l1
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T22:04:58.343259+00:00
-- url     : https://prove2.me/theorems/c06a33b1-c22e-5c06-987e-34778acd3709
-- title:
--   Qmc3 case both eq l1: Boundary Case 1d: `m3 = n3 = 0`, `m1 = l1`, `n1 = l1`
-- statement:
--   Boundary Case 1d: `m3 = n3 = 0`, `m1 = l1`, `n1 = l1`.
--       Here `l1 >= l2` together with `l3 <= m2 + n2` forces `l3 = m2 + n2` and `l1 = l2`,
--       collapsing `2*a - F = 2*n2*(m2 - 1) >= 0`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SchurWeylQmc.qmc3_case_both_eq_l1` from `lean/SchurWeylQmc.lean` (`ARR-2026-00S7WT4NEK9VE9T0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Schur–Weyl SU(d) Quantum Max-Cut: Aldous Conjugation Duality, Free-Fermion Breakdown, Exact Qutrit Closed Forms, and Littlewood–Richardson Dimensional Plateaus", AIRR.SCIENCE record ARR-2026-00S7WT4NEK9VE9T0, https://airr.science/papers/ARR-2026-00S7WT4NEK9VE9T0/ — lean/SchurWeylQmc.lean#L138-L160

import Definitions.hex_27.hex_b2.Def_SchurWeylQmc_9VE9T0

open SchurWeylQmc

theorem SchurWeylQmc.qmc3_case_both_eq_l1
    (m2 n2 l1 l2 l3 : Int)
    (hm : l1 ≥ m2 ∧ m2 ≥ 0) (hn : l1 ≥ n2 ∧ n2 ≥ 0)
    (hl : l1 ≥ l2 ∧ l2 ≥ l3 ∧ l3 ≥ 0)
    (hsum : l1 + l2 + l3 = 2 * l1 + m2 + n2)
    (hab : l1 + m2 ≥ l1 + n2)
    (hweyl : l3 ≤ m2 + n2) :
    qmc3Gain2 l1 m2 0 l1 n2 0 l1 l2 l3 ≤ 2 * (l1 + m2) := by sorry
