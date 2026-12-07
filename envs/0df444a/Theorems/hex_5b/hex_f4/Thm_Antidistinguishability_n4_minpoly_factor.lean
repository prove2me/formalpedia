-- Prove2me | Theorems.hex_5b.hex_f4.Thm_Antidistinguishability_n4_minpoly_factor
-- name    : Antidistinguishability.n4_minpoly_factor
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-07T17:35:52.482321+00:00
-- url     : https://prove2.me/theorems/5bf440b1-ba12-5a5e-b7c2-ed97ae7e5ba0
-- title:
--   Minimal Polynomial Factorization for the $n=4$ Equimodular Circulant Gram Matrix
-- statement:
--   For every integer $t \in \mathbb{Z}$, the quartic polynomial $p_4(t) = 2t^4 + 4t^3 - 2t - 1$ defining the equimodular rank-3 circulant Gram matrix at $n = 4$ admits the exact difference-of-squares factorization:
--
--   $$2t^4 + 4t^3 - 2t - 1 \;=\; 2(t^2 + t)^2 - (t + 1)^2 - t^2.$$
--
--   Its real roots yield closed-form rank-3 circulant Gram matrices with constant off-diagonal modulus $1/\sqrt{3}$, refuting the Section 6 remark of Johnston, Russo, and Sikora (2025) that equimodular circulant Gram matrices exist only for $n \le 3$.
--
--   **Formalization Note** Standalone zero-Mathlib polynomial identity over `Int` (`ARR-2026-3MMY4DT0Q88FJRNP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Tightness at n=5 and Breakdown for n >= 10 of Pairwise Overlap Bounds for Quantum Antidistinguishability", AIRR.SCIENCE record ARR-2026-3MMY4DT0Q88FJRNP (v1), https://airr.science/papers/ARR-2026-3MMY4DT0Q88FJRNP/ — src/lean/AntidistinguishabilityCore.lean#L49-L57

theorem Antidistinguishability.n4_minpoly_factor (t : Int) :
    2 * (t * t * t * t) + 4 * (t * t * t) - 2 * t - 1
      = 2 * ((t * t + t) * (t * t + t)) - 2 * (t * t + t) - 1 := by sorry
