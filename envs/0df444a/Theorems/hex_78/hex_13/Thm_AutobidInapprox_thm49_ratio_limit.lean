-- Prove2me | Theorems.hex_78.hex_13.Thm_AutobidInapprox_thm49_ratio_limit
-- name    : AutobidInapprox.thm49_ratio_limit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T04:27:04.806817+00:00
-- url     : https://prove2.me/theorems/7813dc39-71e8-5300-96dd-4b635be33e81
-- title:
--   Theorem 4.9 ratio limit: $\frac{2}{2-1/e+\delta+E}\to\frac{2e}{2e-1}$
-- statement:
--   This is the limit computation that closes the proof of Theorem 4.9 ("the claim follows from Theorem 4.2", p. 36). It shows that the welfare gap of the reduction approaches the factor $2e/(2e-1)$.
--
--   **Setting.** Fix a responsiveness constant $c > 0$ and a target loss $\varepsilon' > 0$. For parameters $\varepsilon, \alpha, \delta \ge 0$, a horizon $T$, and $s$ defined by $1 + cs = (1+\varepsilon)/(1-\varepsilon^2)$, let
--
--   $$
--   E = 4\varepsilon + \varepsilon(1+\varepsilon) + \frac{2\varepsilon}{c(1-\varepsilon)} + \alpha + \frac1T + s + 3\varepsilon(1+s)
--   $$
--
--   be the error term of the NO-case welfare bound of the reduction.
--
--   **Statement.** There is a threshold $\varepsilon_0 > 0$ with the following property. Whenever $0 < \varepsilon < \varepsilon_0$, $0 \le \alpha < \varepsilon_0$, $0 \le \delta < \varepsilon_0$ and $T > 1/\varepsilon_0$,
--
--   $$
--   \frac{2}{1 + \big(1 - \tfrac1e + \delta\big) + E} \;>\; \frac{2e}{2e-1} - \varepsilon' .
--   $$
--
--   **Role.** In the YES case of the reduction, some responsive sequence has welfare at least $2|\mathcal C|$. In the NO case of Feige's MaxCover gap (Theorem 4.2), at most a $1-1/e+\delta$ fraction of clauses can be satisfied, so every responsive sequence has welfare at most $|\mathcal C|(1 + (1-1/e+\delta) + E)$; see [the instance-level gap](p2m:theorem/91a17b00-3059-5b01-a008-cad9e7a42c18). This lemma shows that the ratio of the two exceeds $2e/(2e-1) - \varepsilon'$ once all parameters are small, which is the inapproximability factor in Theorem 4.9.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, proof of Theorem 4.9, final display and 'the claim follows from Theorem 4.2' (p. 36); Theorem 4.2 (Feige) p. 18

import Mathlib

namespace AutobidInapprox

/-- **The welfare ratio of Theorem 4.9 tends to `2e/(2e − 1)`** (arXiv:2602.09110v1, proof of
Theorem 4.9, pp. 35-36, "the claim follows from Theorem 4.2"). Fix a responsiveness constant
`c > 0` and a target loss `ε' > 0`. There is a threshold `ε₀ > 0` such that for all `0 < ε < ε₀`,
`0 ≤ α < ε₀`, `0 ≤ δ < ε₀`, `T > 1/ε₀` and `s` with `1 + cs = (1+ε)/(1−ε²)`, the ratio between the
YES-case welfare `2|C|` and the NO-case bound `|C|(1 + (1 − 1/e + δ) + E)` with
`E = 4ε + ε(1+ε) + 2ε/(c(1−ε)) + α + 1/T + s + 3ε(1+s)` exceeds `2e/(2e − 1) − ε'`. -/
theorem thm49_ratio_limit (c ε' : ℝ) (hc : 0 < c) (hε' : 0 < ε') :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε α δ s : ℝ, ∀ T : ℕ, 0 < ε → ε < ε₀ → 0 ≤ α → α < ε₀ → 0 ≤ δ →
      δ < ε₀ → 1 / ε₀ < T → 1 + c * s = (1 + ε) / (1 - ε ^ 2) →
      2 * Real.exp 1 / (2 * Real.exp 1 - 1) - ε' <
        2 / (1 + (1 - 1 / Real.exp 1 + δ) + (4 * ε + ε * (1 + ε) + 2 * ε / (c * (1 - ε)) + α +
          1 / (T : ℝ) + s + 3 * ε * (1 + s))) := by
  sorry

end AutobidInapprox
