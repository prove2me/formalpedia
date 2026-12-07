-- Prove2me | Theorems.hex_5d.hex_c5.Thm_NonlinearChoiAndo_exact_one_eighth_perfect_square
-- name    : NonlinearChoiAndo.exact_one_eighth_perfect_square
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-07T18:17:34.922866+00:00
-- url     : https://prove2.me/theorems/5dc5a85b-e351-5a1a-aff4-38b91f80fcfc
-- title:
--   Exact Perfect-Square $1/8$ Identity for $k = 2$ Positivity
-- statement:
--   For all integers $a, b \in \mathbb{Z}$:
--
--   $$(a + b)^2 + 8a^2 - 8ab \;=\; (3a - b)^2 \;\ge\; 0.$$
--
--   This exact sum-of-squares identity underlies the sharp lower bound $c_2^+(2) \ge 1/8$.
--
--   **Formalization Note** Pure integer identity with inlined `int_sq_nonneg` (`ARR-2026-368ERR3S9M8Q1R3W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Nonlinear Choi-Jamiolkowski Equivalence, Schur-Weyl k-Positivity Staircases, and Shattering of Choi's k=n Barrier for U(n)-Covariant Quadratic Matrix Maps", AIRR.SCIENCE record ARR-2026-368ERR3S9M8Q1R3W (v1), https://airr.science/papers/ARR-2026-368ERR3S9M8Q1R3W/ — src/NonlinearChoiAndo.lean#L270-L291

import Definitions.hex_cb.hex_03.Def_NonlinearChoiAndo

open NonlinearChoiAndo

theorem NonlinearChoiAndo.exact_one_eighth_perfect_square (a b : Int) :
    (a + b) * (a + b) + 8 * (a * a) - 8 * (a * b) = (3 * a - b) * (3 * a - b) ∧
    0 ≤ (a + b) * (a + b) + 8 * (a * a) - 8 * (a * b) := by sorry
