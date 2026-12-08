-- Prove2me | Theorems.hex_4e.hex_4f.Thm_BrickworkShadows_eq_74_75
-- name    : BrickworkShadows.eq_74_75
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:40:02.64862+00:00
-- url     : https://prove2.me/theorems/4e4ff15e-28d5-5abd-b7b1-ffb9d067e6bd
-- title:
--   Eqs. (74)-(75) — constants $2<1/a<2.1$, $1/(1-|b/a|^2)\le1.2$, $1/(1+|b/a|^2)\ge.89$ and $0.8\cdot2^n\le1/\Sigma_{pb}(n)\le1.2\cdot2.1^n$
-- statement:
--   With $a=(\sqrt{41}+5)^{1/2}/(5\sqrt2)$ and $|b/a|=((\sqrt{41}-5)/(\sqrt{41}+5))^{1/2}$: $2<1/a<2.1$, $1/(1-|b/a|^2)\le1.2$, $1/(1+|b/a|^2)\ge0.89$, $|b/a|<1$; and for every even $n\ge2$, $\Sigma_{pb}(n)=a^n+b^n>0$, $1/\Sigma_{pb}(n)\le\frac1{a^n}\frac1{1-|b/a|^2}\le1.2\cdot2.1^n$ (Eq. (74)) and $1/\Sigma_{pb}(n)\ge\frac1{a^n}\frac1{1+|b/a|^2}\ge0.8\cdot2^n$ (Eq. (75)).
--
--   Differences from the source:
--   - reading: b = i(√41 − 5)^{1/2}/(5√2) complex, Σ_pb(n) = a^n + b^n → real r = |b/a| and Σ_pb(2M) = a^{2M} + (−1)^M r^{2M} a^{2M}; reason: b^n = (−1)^{n/2} r^n a^n for even n
--   - encoding: bounds on 1/Σ_pb(n), n even ≥ 2 → n = 2M, M ≥ 1; 1/Σ_pb(n) ≤ X written 1 ≤ Σ_pb(n)·X and 1/Σ_pb(n) ≥ Y written Σ_pb(n)·Y ≤ 1, with 0 < Σ_pb(n) stated; reason: equivalent for Σ_pb(n) > 0, which is a conclusion; avoids the x/0 = 0 default
-- source:
--   arXiv:2211.09835v2, App. D, Eqs. (74)-(75), p. 24

import Mathlib
import Definitions.hex_47.hex_de.Def_BrickworkShadows_ClosedForms

namespace BrickworkShadows

/-- arXiv:2211.09835v2, App. D, Eqs. (74)-(75), p. 24. With `a = (√41 + 5)^{1/2}/(5√2)` and
`|b/a| = r = ((√41 − 5)/(√41 + 5))^{1/2}` (`b = i(√41 − 5)^{1/2}/(5√2)`): `2 < 1/a < 2.1`,
`1/(1 − |b/a|²) ≤ 1.2`, `1/(1 + |b/a|²) ≥ .89`, `|b/a| < 1`, and for every even `n = 2M ≥ 2`,
`Σ_pb(n) = a^n + b^n` (`b^n = (−1)^{n/2} r^n a^n`), `Σ_pb(n) > 0`,
`1/Σ_pb(n) ≤ (1/a^n)(1/(1 − |b/a|²)) ≤ 1.2 · 2.1^n` (Eq. (74)) and
`1/Σ_pb(n) ≥ (1/a^n)(1/(1 + |b/a|²)) ≥ 0.8 · 2^n` (Eq. (75)); the comparisons with `1/Σ_pb(n)` are
written multiplicatively. -/
theorem eq_74_75 :
    2 < 1 / constA ∧ 1 / constA < 2.1 ∧ 1 / (1 - constR ^ 2) ≤ 1.2 ∧
    0.89 ≤ 1 / (1 + constR ^ 2) ∧ constR < 1 ∧
    ∀ M : ℕ, 1 ≤ M →
      sigmaPB (2 * M) = constA ^ (2 * M) + (-1) ^ M * constR ^ (2 * M) * constA ^ (2 * M) ∧
      0 < sigmaPB (2 * M) ∧
      1 ≤ sigmaPB (2 * M) * (1 / constA ^ (2 * M) * (1 / (1 - constR ^ 2))) ∧
      1 / constA ^ (2 * M) * (1 / (1 - constR ^ 2)) ≤ 1.2 * 2.1 ^ (2 * M) ∧
      sigmaPB (2 * M) * (1 / constA ^ (2 * M) * (1 / (1 + constR ^ 2))) ≤ 1 ∧
      0.8 * 2 ^ (2 * M) ≤ 1 / constA ^ (2 * M) * (1 / (1 + constR ^ 2)) := by sorry

end BrickworkShadows
