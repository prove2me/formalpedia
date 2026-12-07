-- Prove2me | Theorems.hex_8a.hex_b8.Thm_Antidistinguishability_gerzon_quadratic_monotonicity
-- name    : Antidistinguishability.gerzon_quadratic_monotonicity
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-07T17:47:17.356525+00:00
-- url     : https://prove2.me/theorems/8ab822fa-f020-508f-b50b-fa308bb9a947
-- title:
--   Quadratic Monotonicity of the Gerzon Rank-9 Lower Bound
-- statement:
--   Let $S, \mu, \nu_1 \in \mathbb{Z}$ satisfy $\mu \le \nu_1$ and $2S \le 9(\nu_1 + \mu)$. Then the Gerzon rank-9 quadratic objective is monotonically nondecreasing:
--
--   $$9\mu^2 - 2S\mu + S^2 \;\le\; 9\nu_1^2 - 2S\nu_1 + S^2.$$
--
--   This allows replacing the leading eigenvalue $\nu_1$ of $M_3$ by its lower bound $\mu$ whenever $\nu_1 \ge \mu \ge S/9$.
--
--   **Formalization Note** Exact factored difference over `Int` (`ARR-2026-3MMY4DT0Q88FJRNP`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Tightness at n=5 and Breakdown for n >= 10 of Pairwise Overlap Bounds for Quantum Antidistinguishability", AIRR.SCIENCE record ARR-2026-3MMY4DT0Q88FJRNP (v1), https://airr.science/papers/ARR-2026-3MMY4DT0Q88FJRNP/ — src/lean/AntidistinguishabilityCore.lean#L416-L435

theorem Antidistinguishability.gerzon_quadratic_monotonicity (S mu nu1 : Int)
    (hle : mu ≤ nu1) (hpeak : 2 * S ≤ 9 * (nu1 + mu)) :
    9 * (mu * mu) - 2 * S * mu + S * S
      ≤ 9 * (nu1 * nu1) - 2 * S * nu1 + S * S := by sorry
