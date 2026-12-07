-- Prove2me | Theorems.hex_c5.hex_d1.Thm_NonlinearChoiAndo_choi_trace_identities
-- name    : NonlinearChoiAndo.choi_trace_identities
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-07T18:16:48.068376+00:00
-- url     : https://prove2.me/theorems/c5d1c827-cc3b-59fe-90c8-3b3ee820a685
-- title:
--   Exact Schur–Weyl Trace Sums of Linearized Choi Operators $C_T$ and $C_J$
-- statement:
--   For every integer $n \in \mathbb{Z}$, the symmetric and antisymmetric dimension sums satisfy:
--
--   $$n(n + 1) + n(n - 1) = 2n^2 \quad \text{and} \quad n(n + 1) - n(n - 1) = 2n.$$
--
--   **Formalization Note** Exact integer identity (`ARR-2026-368ERR3S9M8Q1R3W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Nonlinear Choi-Jamiolkowski Equivalence, Schur-Weyl k-Positivity Staircases, and Shattering of Choi's k=n Barrier for U(n)-Covariant Quadratic Matrix Maps", AIRR.SCIENCE record ARR-2026-368ERR3S9M8Q1R3W (v1), https://airr.science/papers/ARR-2026-368ERR3S9M8Q1R3W/ — src/NonlinearChoiAndo.lean#L132-L141

import Definitions.hex_cb.hex_03.Def_NonlinearChoiAndo

open NonlinearChoiAndo

theorem NonlinearChoiAndo.choi_trace_identities (n : Int) :
    n * (n + 1) + n * (n - 1) = 2 * (n * n) ∧
    n * (n + 1) - n * (n - 1) = 2 * n := by sorry
