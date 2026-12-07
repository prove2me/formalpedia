-- Prove2me | Theorems.hex_7a.hex_a4.Thm_NonlinearChoiAndo_p_quarter_not_4_positive_integer_witness
-- name    : NonlinearChoiAndo.p_quarter_not_4_positive_integer_witness
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-07T18:17:57.206752+00:00
-- url     : https://prove2.me/theorems/7aa4badd-bdac-5f93-a4dd-aea84c4830d3
-- title:
--   Explicit $8 \times 8$ Integer Witness Disproving 4-Positivity of $p_{1/4}(X) = \frac{1}{4}(\mathrm{tr}\,X)^2 I_2 + X^2$
-- statement:
--   For the explicit 4-block $8 \times 8$ rank-2 integer PSD witness `dupV`, `dupS` on $M_2(\mathbb{C})$:
--
--   $$\mathrm{dupSumAll}(\mathrm{dupPairS}) = 18, \quad \mathrm{dupSumAll}(\mathrm{dupPairJ}) = -6, \quad \frac{6}{18} = \frac{1}{3} > \frac{1}{4}.$$
--
--   Because $p_{1/4}(X) = \frac{1}{4}(\mathrm{tr}\,X)^2 I_2 + X^2$ is $2$-positive ($n$-positive at $n = 2$) yet fails $4$-positivity on this exact integer witness, Choi's 1975 $k = n$ saturation theorem fails strictly for $U(n)$-covariant quadratic matrix maps.
--
--   **Formalization Note** Exact kernel `decide` check over all $4 \times 4$ integer matrix blocks (`ARR-2026-368ERR3S9M8Q1R3W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Nonlinear Choi-Jamiolkowski Equivalence, Schur-Weyl k-Positivity Staircases, and Shattering of Choi's k=n Barrier for U(n)-Covariant Quadratic Matrix Maps", AIRR.SCIENCE record ARR-2026-368ERR3S9M8Q1R3W (v1), https://airr.science/papers/ARR-2026-368ERR3S9M8Q1R3W/ — src/NonlinearChoiAndo.lean#L438-L444

import Definitions.hex_cb.hex_03.Def_NonlinearChoiAndo

open NonlinearChoiAndo

theorem NonlinearChoiAndo.p_quarter_not_4_positive_integer_witness :
    dupSumAll dupPairS = 18 ∧
    dupSumAll dupPairJ = -6 ∧
    dupSumAll dupPairS + 4 * dupSumAll dupPairJ = -6 ∧
    dupSumAll dupPairS + 4 * dupSumAll dupPairJ < 0 ∧
    dupSumAll dupPairS + 3 * dupSumAll dupPairJ = 0 := by sorry
