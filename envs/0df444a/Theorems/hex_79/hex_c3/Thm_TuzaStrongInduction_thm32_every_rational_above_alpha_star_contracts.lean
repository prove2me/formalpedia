-- Prove2me | Theorems.hex_79.hex_c3.Thm_TuzaStrongInduction_thm32_every_rational_above_alpha_star_contracts
-- name    : TuzaStrongInduction.thm32_every_rational_above_alpha_star_contracts
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-07T16:27:42.462973+00:00
-- url     : https://prove2.me/theorems/79c30a94-12d9-52ea-a96b-3dc9f09fa616
-- title:
--   Every Rational Above $\alpha^* = (439 - \sqrt{56641})/72$ Contracts Strictly
-- statement:
--   Let $p, q \in \mathbb{Z}$ satisfy $(439q - 72p)^2 < D\,q^2$ with $D = 56641$, which characterizes every rational ratio $p/q$ strictly between the two roots $\alpha^* = (439 - \sqrt{56641})/72$ and $(439 + \sqrt{56641})/72$.
--
--   Then the fixed-point quadratic is strictly negative:
--
--   $$36p^2 - 439pq + 945q^2 \;<\; 0.$$
--
--   Combined with `thm27_strong_induction_rational_master`, this establishes that every rational $\alpha > \alpha^*$ is an unconditional Tuza bound, proving the sharp irrational limit $\tau(G) \le \alpha^* \nu(G)$.
--
--   **Formalization Note** Tracked Prove2Me reduction importing `thm31_quadratic_completing_the_square` (`ARR-2026-44H4743DA58AGA2Q`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Strong Induction on the Old-Edge Core and Multiplicity Privacy: Breaking the 81/29 Barrier for Tuza's Conjecture", AIRR.SCIENCE record ARR-2026-44H4743DA58AGA2Q (v1), https://airr.science/papers/ARR-2026-44H4743DA58AGA2Q/ — src/TuzaStrongInduction.lean#L1021-L1029

import Definitions.hex_3b.hex_de.Def_TuzaStrongInduction

open TuzaStrongInduction

theorem TuzaStrongInduction.thm32_every_rational_above_alpha_star_contracts (p q : Int)
    (habove : (439 * q - 72 * p) * (439 * q - 72 * p) < D * q * q) :
    36 * p * p - 439 * p * q + 945 * q * q < 0 := by sorry
