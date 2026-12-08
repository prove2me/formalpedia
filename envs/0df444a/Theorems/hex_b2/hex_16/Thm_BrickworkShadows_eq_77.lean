-- Prove2me | Theorems.hex_b2.hex_16.Thm_BrickworkShadows_eq_77
-- name    : BrickworkShadows.eq_77
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:40:02.191575+00:00
-- url     : https://prove2.me/theorems/b216cead-54b5-5ad7-9076-36a7341dcbd1
-- title:
--   Eqs. (76)-(77) — $\Sigma_{ob}(n)=ca^n(1-(-1)^{n/2}(d'/c)|b/a|^n)$ and $0.3\cdot2^n<1/\Sigma_{ob}(n)<0.6\cdot2.1^n$ for $n\ge4$
-- statement:
--   With $c=5(25-3\sqrt{41})/(2\sqrt{41})$ and $d'=5(25+3\sqrt{41})/(2\sqrt{41})$: for every even $n\ge2$, $\Sigma_{ob}(n)=ca^n-d'b^n=ca^n\big(1-(-1)^{n/2}(d'/c)|b/a|^n\big)$ (Eq. (76)); $(d'/c)|b/a|^4<1$; and for every even $n\ge4$, $\Sigma_{ob}(n)>0$ and $0.3\cdot2^n<\frac1{ca^n}\frac1{1+(d'/c)|b/a|^4}\le\frac1{\Sigma_{ob}(n)}\le\frac1{ca^n}\frac1{1-(d'/c)|b/a|^4}<0.6\cdot2.1^n$ (Eq. (77)).
--
--   Differences from the source:
--   - reading: 1/Σ_ob(n) = 1/(c a^n + d b^n) "up to adjusting the phase of b"; the constant is called d → Σ_ob(2M) = c a^{2M}(1 − (−1)^M (d'/c) r^{2M}) with the real r = |b/a|; the constant is named d' (constD); reason: with the paper's b, b^n = (−1)^{n/2} r^n a^n, so Σ_ob(n) = c a^n − d' b^n; the paper's d is a constant, not the dimension
--   - encoding: bounds on 1/Σ_ob(n) → written multiplicatively with 0 < Σ_ob(n) stated, n = 2M; reason: equivalent for Σ_ob(n) > 0; avoids the x/0 = 0 default
-- source:
--   arXiv:2211.09835v2, App. D, Eqs. (76)-(77), p. 24

import Mathlib
import Definitions.hex_47.hex_de.Def_BrickworkShadows_ClosedForms

namespace BrickworkShadows

/-- arXiv:2211.09835v2, App. D, Eqs. (76)-(77), p. 24. With `a`, `r = |b/a|` as in Eq. (74) and
`c = 5(25 − 3√41)/(2√41)`, `d' = 5(25 + 3√41)/(2√41)` (the paper's `d`): for every even `n = 2M ≥ 2`,
`Σ_ob(n) = c a^n − d' b^n = c a^n (1 − (−1)^{n/2}(d'/c) r^n)` (Eq. (76), "up to adjusting the phase of
`b`"); `(d'/c)|b/a|⁴ < 1`; and for every even `n ≥ 4`, `Σ_ob(n) > 0` and
`0.3 · 2^n < (1/(c a^n))(1/(1 + (d'/c)|b/a|⁴)) ≤ 1/Σ_ob(n) ≤ (1/(c a^n))(1/(1 − (d'/c)|b/a|⁴))
< 0.6 · 2.1^n` (Eq. (77)); the comparisons with `1/Σ_ob(n)` are written multiplicatively. -/
theorem eq_77 :
    (∀ M : ℕ, 1 ≤ M →
      sigmaOB (2 * M) =
        constC * constA ^ (2 * M) * (1 - (-1) ^ M * (constD / constC) * constR ^ (2 * M))) ∧
    (constD / constC) * constR ^ 4 < 1 ∧
    ∀ M : ℕ, 2 ≤ M →
      0 < sigmaOB (2 * M) ∧
      0.3 * 2 ^ (2 * M) <
        1 / (constC * constA ^ (2 * M)) * (1 / (1 + (constD / constC) * constR ^ 4)) ∧
      sigmaOB (2 * M) *
        (1 / (constC * constA ^ (2 * M)) * (1 / (1 + (constD / constC) * constR ^ 4))) ≤ 1 ∧
      1 ≤ sigmaOB (2 * M) *
        (1 / (constC * constA ^ (2 * M)) * (1 / (1 - (constD / constC) * constR ^ 4))) ∧
      1 / (constC * constA ^ (2 * M)) * (1 / (1 - (constD / constC) * constR ^ 4)) <
        0.6 * 2.1 ^ (2 * M) := by sorry

end BrickworkShadows
