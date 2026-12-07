-- Prove2me | Theorems.hex_96.hex_02.Thm_TuzaStrongInduction_thm26_rational_inductive_step_closure
-- name    : TuzaStrongInduction.thm26_rational_inductive_step_closure
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-07T16:24:23.336249+00:00
-- url     : https://prove2.me/theorems/9602c543-303e-50d7-be98-1e6f14a58d84
-- title:
--   Rational Inductive-Step Closure ($q\,\tau \le p\,n$)
-- statement:
--   Let $P : \mathrm{TuzaParams}$ with $P.n \ge 0$, and let $p, q \in \mathbb{Z}$ satisfy $3p < 20q$, $36p^2 - 439pq + 945q^2 \le 0$, and `ValidSystem P p q`.
--
--   Then the rational induction invariant closes in one step:
--
--   $$q\,P.\tau \;\le\; p\,P.n.$$
--
--   This theorem combines the master Farkas contraction inequality with the quadratic self-contraction criterion to establish the inductive step for every rational $\alpha = p/q \in [\alpha^*, 20/3)$.
--
--   **Formalization Note** Tracked Prove2Me reduction importing `thm20_master_one_step_contraction` and `thm24_self_contraction_iff_quadratic` (`ARR-2026-44H4743DA58AGA2Q`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Strong Induction on the Old-Edge Core and Multiplicity Privacy: Breaking the 81/29 Barrier for Tuza's Conjecture", AIRR.SCIENCE record ARR-2026-44H4743DA58AGA2Q (v1), https://airr.science/papers/ARR-2026-44H4743DA58AGA2Q/ — src/TuzaStrongInduction.lean#L820-L864

import Definitions.hex_3b.hex_de.Def_TuzaStrongInduction

open TuzaStrongInduction

theorem TuzaStrongInduction.thm26_rational_inductive_step_closure (P : TuzaParams) (p q : Int)
    (hn : 0 ≤ P.n) (hp : 3 * p < 20 * q)
    (hquad : 36 * p * p - 439 * p * q + 945 * q * q ≤ 0)
    (V : ValidSystem P p q) :
    q * P.tau ≤ p * P.n := by sorry
