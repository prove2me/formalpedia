-- Prove2me | Theorems.hex_96.hex_ef.Thm_TuzaStrongInduction_thm17_zero_ab_base_bound
-- name    : TuzaStrongInduction.thm17_zero_ab_base_bound
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-07T16:20:05.394483+00:00
-- url     : https://prove2.me/theorems/96ef630d-0ebf-5188-a79e-317f9c79142c
-- title:
--   Zero-$(a+b)$ Base Bound for Rational $\alpha = p/q \ge 2$
-- statement:
--   Let $n, \tau, p, q \in \mathbb{Z}$ with $n \ge 0$, $q > 0$, and $2q \le p$ (so $p/q \ge 2$). If the base-case transversal bound $2\tau \le 3n$ holds (which applies whenever $a + b = 0$, i.e. no active books exist), then
--
--   $$q\,\tau \le p\,n.$$
--
--   This discharges the $a + b = 0$ branch inside the master strong-induction theorem (`thm27_strong_induction_rational_master`).
--
--   **Formalization Note** Pure integer arithmetic with zero non-standard axioms (`ARR-2026-44H4743DA58AGA2Q`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Strong Induction on the Old-Edge Core and Multiplicity Privacy: Breaking the 81/29 Barrier for Tuza's Conjecture", AIRR.SCIENCE record ARR-2026-44H4743DA58AGA2Q (v1), https://airr.science/papers/ARR-2026-44H4743DA58AGA2Q/ — src/TuzaStrongInduction.lean#L313-L332

import Definitions.hex_3b.hex_de.Def_TuzaStrongInduction

open TuzaStrongInduction

theorem TuzaStrongInduction.thm17_zero_ab_base_bound (n tau p q : Int)
    (hn : 0 ≤ n) (hq : 0 < q) (hpq : 2 * q ≤ p) (hI2_zero : 2 * tau ≤ 3 * n) :
    q * tau ≤ p * n := by sorry
