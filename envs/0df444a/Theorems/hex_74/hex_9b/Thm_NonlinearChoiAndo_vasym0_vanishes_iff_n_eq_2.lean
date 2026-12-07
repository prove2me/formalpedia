-- Prove2me | Theorems.hex_74.hex_9b.Thm_NonlinearChoiAndo_vasym0_vanishes_iff_n_eq_2
-- name    : NonlinearChoiAndo.vasym0_vanishes_iff_n_eq_2
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-07T18:16:40.820466+00:00
-- url     : https://prove2.me/theorems/749b309c-68a1-536c-8413-6a6e04579c01
-- title:
--   Exact Cayley–Hamilton Vanishing of the Fourth Schur–Weyl Sector $V_{\mathrm{asym},0}$ iff $n = 2$
-- statement:
--   For every $n \ge 2$, the dimension of the fourth Schur–Weyl sector $V_{\mathrm{asym},0}$ vanishes if and only if $n = 2$:
--
--   $$n(n - 2)(n + 1) = 0 \;\iff\; n = 2.$$
--
--   This explains why the fourth polyhedral facet $\alpha - \beta \ge 0$ of the NL-CP cone collapses uniquely at $n = 2$ via the $2 \times 2$ Cayley–Hamilton identity, while persisting for every $n \ge 3$.
--
--   **Formalization Note** Constructive biconditional over `Nat` (`ARR-2026-368ERR3S9M8Q1R3W`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Nonlinear Choi-Jamiolkowski Equivalence, Schur-Weyl k-Positivity Staircases, and Shattering of Choi's k=n Barrier for U(n)-Covariant Quadratic Matrix Maps", AIRR.SCIENCE record ARR-2026-368ERR3S9M8Q1R3W (v1), https://airr.science/papers/ARR-2026-368ERR3S9M8Q1R3W/ — src/NonlinearChoiAndo.lean#L115-L130

import Definitions.hex_cb.hex_03.Def_NonlinearChoiAndo

open NonlinearChoiAndo

theorem NonlinearChoiAndo.vasym0_vanishes_iff_n_eq_2 (n : Nat) (hn : 2 ≤ n) :
    n * (n - 2) * (n + 1) = 0 ↔ n = 2 := by sorry
