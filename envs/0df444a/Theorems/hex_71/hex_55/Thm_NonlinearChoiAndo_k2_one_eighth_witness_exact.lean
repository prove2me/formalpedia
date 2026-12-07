-- Prove2me | Theorems.hex_71.hex_55.Thm_NonlinearChoiAndo_k2_one_eighth_witness_exact
-- name    : NonlinearChoiAndo.k2_one_eighth_witness_exact
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-07T18:18:07.173308+00:00
-- url     : https://prove2.me/theorems/7155bf48-157e-5d84-bcb4-40bd46c992b4
-- title:
--   Exact $k = 2$ Lower-Bound Witness Attaining $c_2^+(n) \ge 1/8$
-- statement:
--   For arbitrary integers $p, q \in \mathbb{Z}$, evaluates the explicit $2$-block `Mat2` witness $V_1 = \mathrm{diag}(p, q)$ achieving the exact sharp ratio $1/8$, proving $c_2^+(n) \ge 1/8$ for all $n \ge 2$.
--
--   **Formalization Note** Exact algebraic verification on `Mat2` (`ARR-2026-368ERR3S9M8Q1R3W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Nonlinear Choi-Jamiolkowski Equivalence, Schur-Weyl k-Positivity Staircases, and Shattering of Choi's k=n Barrier for U(n)-Covariant Quadratic Matrix Maps", AIRR.SCIENCE record ARR-2026-368ERR3S9M8Q1R3W (v1), https://airr.science/papers/ARR-2026-368ERR3S9M8Q1R3W/ — src/NonlinearChoiAndo.lean#L508-L533

import Definitions.hex_cb.hex_03.Def_NonlinearChoiAndo

open NonlinearChoiAndo

theorem NonlinearChoiAndo.k2_one_eighth_witness_exact (p q : Int) :
    let V1 : Mat2 := ⟨p, 0, 0, q⟩
    let V2 : Mat2 := ⟨0, p, q, 0⟩
    let A := Mat2.mul V1 V1.trans
    let B := Mat2.mul V1 V2.trans
    let C := Mat2.mul V2 V2.trans
    A.tr * A.tr + C.tr * C.tr - 2 * (B.tr * B.tr) = 2 * ((p * p + q * q) * (p * p + q * q)) ∧
    (Mat2.sq A).a + (Mat2.sq C).a - 2 * (Mat2.sq B).a = 2 * (p * p * (p * p - q * q)) := by sorry
