-- Prove2me | Theorems.hex_82.hex_e1.Thm_BKMultiUnit_lemma_E_1
-- name    : BKMultiUnit.lemma_E_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:20:51.397259+00:00
-- url     : https://prove2.me/theorems/82e1aab0-77d7-5b5c-b7b1-fed5358570a0
-- title:
--   Lemma E.1 — logarithmic derivative of RevVCG_{n:n+t}(q*) under the 1/q*-truncated exponential distribution (corrected: q* < 1)
-- statement:
--   **Lemma E.1.** Let $n\ge1$ and $t\ge1$, let $X\sim\mathrm{Beta}(n+1,t)$ with density $p(x)=x^n(1-x)^{t-1}/B(n+1,t)$, and for $q^*\in(0,1)$ let
--   $$p_+(q^*)=\Pr[X\ge q^*]=\int_{q^*}^1p(x)\,dx,\qquad h(q^*)=\mathbb E\bigl[(-\ln X)\mathbf 1\{X\ge q^*\}\bigr]=\int_{q^*}^1(-\ln x)\,p(x)\,dx.$$
--   Write $\mathrm{RevVCG}_{n:n+t}(q^*)$ for the VCG revenue with $n$ units and $n+t$ buyers whose values are i.i.d. from the $\frac1{q^*}$-truncated exponential distribution $F_{(0,1/q^*)}$. Then $q\mapsto\ln\mathrm{RevVCG}_{n:n+t}(q)$ is differentiable at $q^*$ and
--   $$\frac{d\ln\bigl(\mathrm{RevVCG}_{n:n+t}(q^*)\bigr)}{dq^*}=-\frac1{q^*}+\frac1{q^*}\cdot\frac{h(q^*)}{(\ln q^*)^2\cdot\Bigl(1-p_+(q^*)-\frac{h(q^*)}{\ln q^*}\Bigr)}.$$
--
--   Differences from the source:
--   - generalization: t = t_n = ⌈(e^{1/e} − 1)n + 1.05 ln n⌉ and q* ∈ [1/e, 1] (r ∈ [1, e]) → every t ≥ 1 and every q* ∈ (0, 1), as a two-sided derivative; reason: the proof is a calculus identity for F_(0,1/q*) that never uses the value of t_n or q* ≥ 1/e; (0,1) contains the paper's range [1/e, 1) and t = t_n is a special case
--   - correction: the formula at q* = 1 (r = 1) → q* = 1 excluded; reason: the right-hand side divides by ln q* = 0 at q* = 1 and is undefined there (and the revenue formula of the proof divides by ln r* = 0). Excluded case: q* = 1 only
--   - reading: n, the number of units and original buyers of Section E.1 (n ∈ ℕ, as in Theorem 3.2) → 1 ≤ n; reason: at n = 0 no unit is sold, the revenue is 0 and its logarithm is undefined; Theorem 3.2's n ∈ ℕ is read as n ≥ 1
--   - encoding: RevVCG_{n:n+t_n}(q*), a real expected revenue; B(n+1, t_n) the Beta function → (revVCG n (n+t) (truncExp (1/q))).toReal; B as the integral ∫_0^1 x^n(1−x)^{t−1} dx; p_+ and h as interval integrals; HasDerivAt; reason: the revenue is finite (bounded support), so toReal is exact; same instances
-- source:
--   Babaioff, Feng and Luo, Strengthening Bulow-Klemperer-Style Results for Multi-Unit Auctions, arXiv:2602.11959v1, Lemma E.1, p. 37

import Mathlib
import Definitions.hex_4f.hex_b1.Def_BKMultiUnit_revVCG
import Definitions.hex_f5.hex_c9.Def_BKMultiUnit_truncExp
import Definitions.hex_9c.hex_14.Def_BKMultiUnit_betaDensity

open MeasureTheory

namespace BKMultiUnit

/-- **Lemma E.1** (Babaioff, Feng and Luo, arXiv:2602.11959v1, Lemma E.1, p. 37 (PDF p. 37)). Let
`X ∼ Beta(n + 1, t_n)` with density `p(x) ≜ x^n (1 − x)^{t_n − 1} / B(n + 1, t_n)`,
`p₊(q*) ≜ Pr[X ≥ q*] = ∫_{q*}^1 p(x) dx` and `h(q*) ≜ E[(−ln X) · 1{X ≥ q*}] = ∫_{q*}^1 (−ln x) p(x) dx`.
Then
`d ln(RevVCG_{n:n+t_n}(q*)) / dq* = −1/q* + (1/q*) · h(q*) / ((ln q*)² · (1 − p₊(q*) − h(q*)/ln q*))`,
where `RevVCG_{n:n+t_n}(q*)` is the VCG revenue with `n` units, `n + t_n` buyers and values from the
`1/q*`-truncated exponential distribution.

Formalization Note. Stated for every `n ≥ 1`, every number of added buyers `t ≥ 1` (the proof never
uses the value of `t_n`) and every `q* ∈ (0, 1)`, as a two-sided derivative (`HasDerivAt`) of
`q ↦ ln RevVCG_{n:n+t}(F_(0,1/q))`; this contains the paper's range `q* ∈ [1/e, 1)`. The endpoint
`q* = 1` (`r = 1`) is excluded: the formula divides by `ln q* = 0` there. The revenue is the real
number `(revVCG …).toReal` (finite: the support is bounded). `p₊` and `h` are interval integrals of
continuous functions on `[q*, 1] ⊂ (0, 1]`. -/
theorem lemma_E_1 (n t : ℕ) (hn : 1 ≤ n) (ht : 1 ≤ t) (q : ℝ) (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x : ℝ => Real.log (revVCG n (n + t) (truncExp (1 / x))).toReal)
      (-1 / q + 1 / q *
        ((∫ x in q..1, -Real.log x * betaDensity n t x) /
          (Real.log q ^ 2 * (1 - (∫ x in q..1, betaDensity n t x) -
            (∫ x in q..1, -Real.log x * betaDensity n t x) / Real.log q)))) q := by sorry

end BKMultiUnit
