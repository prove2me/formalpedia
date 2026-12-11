-- Prove2me | Theorems.hex_86.hex_ab.Thm_SchurWeylQmc_qmc3_case_n1_eq_l1_m2_zero
-- name    : SchurWeylQmc.qmc3_case_n1_eq_l1_m2_zero
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-11T22:04:52.427571+00:00
-- url     : https://prove2.me/theorems/86abc673-8a16-507c-9720-e9ea381af187
-- title:
--   Qmc3 case n1 eq l1 m2 zero: Boundary Case 1c: `m3 = n3 = 0`, `n1 = l1`, `m2 = 0` (`m1 = a`)
-- statement:
--   Boundary Case 1c: `m3 = n3 = 0`, `n1 = l1`, `m2 = 0` (`m1 = a`).
--       Here `a <= l1` and `a >= l1 + n2` force `n2 = 0`, and Weyl `l3 <= 0 + n2` forces `l3 = 0`!
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `SchurWeylQmc.qmc3_case_n1_eq_l1_m2_zero` from `lean/SchurWeylQmc.lean` (`ARR-2026-00S7WT4NEK9VE9T0`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Schur–Weyl SU(d) Quantum Max-Cut: Aldous Conjugation Duality, Free-Fermion Breakdown, Exact Qutrit Closed Forms, and Littlewood–Richardson Dimensional Plateaus", AIRR.SCIENCE record ARR-2026-00S7WT4NEK9VE9T0, https://airr.science/papers/ARR-2026-00S7WT4NEK9VE9T0/ — lean/SchurWeylQmc.lean#L120-L136

import Definitions.hex_27.hex_b2.Def_SchurWeylQmc_9VE9T0

open SchurWeylQmc

theorem SchurWeylQmc.qmc3_case_n1_eq_l1_m2_zero
    (a n2 l1 l2 l3 : Int)
    (ha : a ≥ 0 ∧ l1 ≥ a) (_hn : l1 ≥ n2 ∧ n2 ≥ 0)
    (hl : l1 ≥ l2 ∧ l2 ≥ l3 ∧ l3 ≥ 0)
    (hsum : l1 + l2 + l3 = a + l1 + n2)
    (hab : a ≥ l1 + n2)
    (hweyl : l3 ≤ n2) :
    qmc3Gain2 a 0 0 l1 n2 0 l1 l2 l3 ≤ 2 * a := by sorry
