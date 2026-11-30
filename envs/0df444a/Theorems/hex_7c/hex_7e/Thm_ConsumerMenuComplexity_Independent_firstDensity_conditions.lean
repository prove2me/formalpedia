-- Prove2me | Theorems.hex_7c.hex_7e.Thm_ConsumerMenuComplexity_Independent_firstDensity_conditions
-- name    : ConsumerMenuComplexity.Independent.firstDensity_conditions
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T03:40:24.022244+00:00
-- url     : https://prove2.me/theorems/7c7ecab0-e8f3-5286-836b-c9cca02efb6a
-- title:
--   Density (19) satisfies (F1)–(F4) with $c=1/8$
-- statement:
--   Let $f_1$ be the normalized density (19): $f_1(v)=Ce^{-v}\sqrt{(v+2)/v}$ for $0<v\le 2$ and $f_1(v)=C\sqrt2\,e^{-v}$ for $v>2$. With $r(v)=v/4+v^2/8$ on $[0,2]$, $f_1$ satisfies:
--
--   1. (F1) $f_1$ is continuous on $(0,\infty)$, piecewise $C^1$ there (the only breakpoint is $v=2$), $v f_1(v)\to0$ as $v\to0^+$ and as $v\to\infty$, and $D_1$ has finite mean;
--   2. (F2) $f_1(v)+f_1'(v)\le 0$ at every $v>0$ where $f_1$ is differentiable;
--   3. (F3) with $c=1/8$: $f_1>0$ on $(0,2)$ and, for almost every $v\in(0,2)$,
--   $$\big(f_1(v)+f_1'(v)\big)\,r(v)+\tfrac18 f_1(v)=0;$$
--   4. (F4) $f_1(v)+f_1'(v)=0$ for almost every $v>2$.
--
--   These are the hypotheses of Lemma 5.2 and Lemma B.1 for the explicit instance of Theorem 5.6.
-- source:
--   Goldner–Mohan–Phung, On the Menu Complexity of Consumer Utility Maximization (STOC 2027 submission #10, Nov 3 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/10.pdf, Appendix B.1, equations (19)-(20) and 'Checking the conditions', PDF p.33-34 (printed p.32-33)

import Mathlib
import Definitions.hex_cf.hex_58.Def_ConsumerMenuComplexity_Independent_Basics
open MeasureTheory
open scoped ENNReal NNReal

namespace ConsumerMenuComplexity.Independent

/-- "Checking the conditions", PDF p.33: density (19) satisfies (F1)-(F4) with `c = 1/8`. -/
theorem firstDensity_conditions :
    F1 firstDensity ∧ F2 firstDensity ∧ F3 firstDensity (1 / 8) ∧ F4 firstDensity := by sorry

end ConsumerMenuComplexity.Independent
