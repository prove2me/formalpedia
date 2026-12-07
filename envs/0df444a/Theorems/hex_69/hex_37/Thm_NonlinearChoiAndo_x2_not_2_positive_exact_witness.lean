-- Prove2me | Theorems.hex_69.hex_37.Thm_NonlinearChoiAndo_x2_not_2_positive_exact_witness
-- name    : NonlinearChoiAndo.x2_not_2_positive_exact_witness
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-07T18:17:02.330294+00:00
-- url     : https://prove2.me/theorems/69377ae3-93d1-5a18-b7cb-89ef97efd341
-- title:
--   Exact Witness Showing $X \mapsto X^2$ Fails 2-Positivity at $n = 2$
-- statement:
--   Constructs an explicit integer rank-1 $2 \times 2$ block PSD matrix whose elementwise squaring under $X \mapsto X^2$ has a strictly negative quadratic form, proving $X^2$ is positive ($1$-positive) yet fails $2$-positivity.
--
--   **Formalization Note** Exact integer witness evaluation on `Mat2` (`ARR-2026-368ERR3S9M8Q1R3W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Nonlinear Choi-Jamiolkowski Equivalence, Schur-Weyl k-Positivity Staircases, and Shattering of Choi's k=n Barrier for U(n)-Covariant Quadratic Matrix Maps", AIRR.SCIENCE record ARR-2026-368ERR3S9M8Q1R3W (v1), https://airr.science/papers/ARR-2026-368ERR3S9M8Q1R3W/ — src/NonlinearChoiAndo.lean#L185-L203

import Definitions.hex_cb.hex_03.Def_NonlinearChoiAndo

open NonlinearChoiAndo

theorem NonlinearChoiAndo.x2_not_2_positive_exact_witness :
    let V1 : Mat2 := ⟨1, 0, 0, 3⟩
    let V2 : Mat2 := ⟨0, 1, 3, 0⟩
    let A := Mat2.mul V1 V1.trans
    let B := Mat2.mul V1 V2.trans
    let C := Mat2.mul V2 V2.trans
    let A2 := Mat2.sq A
    let B2 := Mat2.sq B
    let C2 := Mat2.sq C
    A = ⟨1, 0, 0, 9⟩ ∧ B = ⟨0, 3, 3, 0⟩ ∧ C = ⟨1, 0, 0, 9⟩ ∧
    A2.a + C2.a - 2 * B2.a = -16 ∧
    A2.a + C2.a - 2 * B2.a < 0 := by sorry
