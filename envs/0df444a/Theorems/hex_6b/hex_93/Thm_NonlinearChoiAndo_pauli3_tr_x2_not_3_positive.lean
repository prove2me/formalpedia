-- Prove2me | Theorems.hex_6b.hex_93.Thm_NonlinearChoiAndo_pauli3_tr_x2_not_3_positive
-- name    : NonlinearChoiAndo.pauli3_tr_x2_not_3_positive
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-07T18:17:17.22726+00:00
-- url     : https://prove2.me/theorems/6b93a76e-c10f-5667-b93c-7a80825a4334
-- title:
--   Exact 3-Pauli Witness: $\mathrm{tr}(X^2)$ Fails 3-Positivity at $n = 2$ ($\det = -32$)
-- statement:
--   Using the three integer Pauli matrices `pI`, `pJ`, `pZ`, the $3 \times 3$ Gram matrix of $\mathrm{tr}(X^2)$ has exact determinant $-32 < 0$, proving that the scalar quadratic map $X \mapsto \mathrm{tr}(X^2)$ is 2-positive for all $n \ge 1$ yet fails 3-positivity already at $n = 2$.
--
--   **Formalization Note** Exact `decide` verification on `pauliPairTrSq` (`ARR-2026-368ERR3S9M8Q1R3W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Nonlinear Choi-Jamiolkowski Equivalence, Schur-Weyl k-Positivity Staircases, and Shattering of Choi's k=n Barrier for U(n)-Covariant Quadratic Matrix Maps", AIRR.SCIENCE record ARR-2026-368ERR3S9M8Q1R3W (v1), https://airr.science/papers/ARR-2026-368ERR3S9M8Q1R3W/ — src/NonlinearChoiAndo.lean#L236-L252

import Definitions.hex_cb.hex_03.Def_NonlinearChoiAndo

open NonlinearChoiAndo

theorem NonlinearChoiAndo.pauli3_tr_x2_not_3_positive :
    let b11 := pauliPairTrSq pI pI
    let b12 := pauliPairTrSq pI pJ
    let b13 := pauliPairTrSq pI pZ
    let b22 := pauliPairTrSq pJ pJ
    let b23 := pauliPairTrSq pJ pZ
    let b33 := pauliPairTrSq pZ pZ
    b11 = 2 ∧ b12 = -2 ∧ b13 = 2 ∧ b22 = 2 ∧ b23 = 2 ∧ b33 = 2 ∧
    b11 + b22 + b33 + 2 * b12 - 2 * b13 - 2 * b23 = -6 ∧
    b11 + b12 - b13 = -2 ∧
    b12 + b22 - b23 = -2 ∧
    b13 + b23 - b33 = 2 ∧
    b11 * (b22 * b33 - b23 * b23) - b12 * (b12 * b33 - b23 * b13) + b13 * (b12 * b23 - b22 * b13) = -32 := by sorry
