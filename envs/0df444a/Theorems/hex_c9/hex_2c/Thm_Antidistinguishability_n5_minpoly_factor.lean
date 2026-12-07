-- Prove2me | Theorems.hex_c9.hex_2c.Thm_Antidistinguishability_n5_minpoly_factor
-- name    : Antidistinguishability.n5_minpoly_factor
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-07T17:39:59.024479+00:00
-- url     : https://prove2.me/theorems/c92ce4e4-3d7d-5391-8a0f-866de08719f5
-- title:
--   Minimal Polynomial Factorization for the $n=5$ Equimodular Circulant Gram Matrix
-- statement:
--   For every $t \in \mathbb{Z}$, the quartic minimal polynomial $p_5(t) = t^4 + 2t^3 + t^2 - 2t - 1$ governing the $n = 5$ equimodular rank-3 circulant family factors as:
--
--   $$t^4 + 2t^3 + t^2 - 2t - 1 \;=\; (t^2 + t + 1)^2 - 2(t + 1)^2.$$
--
--   This yields closed-form roots in $\mathbb{Q}(\sqrt{2}, \sqrt{5})$ giving exact rank-3 circulant Gram matrices at $n = 5$ with constant off-diagonal modulus $\sqrt{3/8}$.
--
--   **Formalization Note** Standalone integer identity (`ARR-2026-3MMY4DT0Q88FJRNP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Tightness at n=5 and Breakdown for n >= 10 of Pairwise Overlap Bounds for Quantum Antidistinguishability", AIRR.SCIENCE record ARR-2026-3MMY4DT0Q88FJRNP (v1), https://airr.science/papers/ARR-2026-3MMY4DT0Q88FJRNP/ — src/lean/AntidistinguishabilityCore.lean#L117-L128

theorem Antidistinguishability.n5_minpoly_factor (t : Int) :
    (t * t * t * t) + 2 * (t * t * t) + t * t - 2 * t - 1
      = (t * t + t + 1) * (t * t + t + 1) - 2 * ((t + 1) * (t + 1)) := by sorry
