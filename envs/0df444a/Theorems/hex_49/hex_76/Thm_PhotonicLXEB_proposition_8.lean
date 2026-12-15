-- Prove2me | Theorems.hex_49.hex_76.Thm_PhotonicLXEB_proposition_8
-- name    : PhotonicLXEB.proposition_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:10:12.06379+00:00
-- url     : https://prove2.me/theorems/497651df-4fca-56f3-9cac-96afccc3d4ca
-- title:
--   Proposition 8: $\sum_{a,b}\binom{a+b}a^2x^ay^b=(1-2x-2y+x^2-2xy+y^2)^{-1/2}$
-- statement:
--   Let $F(x,y)=\sum_{a,b\ge0}\binom{a+b}{a}^2x^ay^b$ (B2) and $Q=1-2x-2y+x^2-2xy+y^2$. Then $F=1/\sqrt Q$ (B3), in both senses:
--
--   (a) as formal power series over $\mathbb Q$ in $x,y$: $F^2\cdot Q=1$ (and $F$ has constant term $1$, so $F$ is the reciprocal square root of $Q$ with constant term $1$);
--
--   (b) for all real $x,y$ with $\sqrt{|x|}+\sqrt{|y|}<1$, the double series converges (unconditionally) to $1/\sqrt{Q(x,y)}$.
--
--   Differences from the source:
--   - reading: "F(x, y) admits the closed form 1/√(…)" with no domain stated → (a) the formal identity F²·Q = 1 in ℚ⟦x, y⟧ and (b) HasSum to 1/√Q for real x, y with √|x| + √|y| < 1; reason: the paper states the identity without a domain; (a) is the generating-function identity and (b) holds on the region of absolute convergence of (B2)
-- source:
--   arXiv:2604.15258v2, Proposition 8, p. 30

import Mathlib

open MvPowerSeries

namespace PhotonicLXEB

/-- **Proposition 8**, Kolarovszki, Kaposi, Zimborás, Oszmaniec, arXiv:2604.15258v2,
Proposition 8, Eqs. (B2)–(B3), p. 30. The bivariate generating function
`F(x, y) = Σ_{a,b≥0} C(a + b, a)² x^a y^b` has the closed form
`F(x, y) = 1/√(1 − 2x − 2y + x² − 2xy + y²)`:

(a) as formal power series in `ℚ⟦x, y⟧` (`x = X 0`, `y = X 1`), `F² · (1 − 2x − 2y + x² − 2xy + y²) = 1`
(and `F` has constant term `1`, so `F` is the reciprocal square root with constant term `1`);
(b) as functions: for all real `x, y` with `√|x| + √|y| < 1` (the domain of absolute convergence of
the series) the double series converges to `1/√(1 − 2x − 2y + x² − 2xy + y²)`. -/
theorem proposition_8 :
    (let F : MvPowerSeries (Fin 2) ℚ := fun s => ((Nat.choose (s 0 + s 1) (s 0) : ℚ)) ^ 2
     F ^ 2 * (1 - 2 * X 0 - 2 * X 1 + X 0 ^ 2 - 2 * X 0 * X 1 + X 1 ^ 2) = 1) ∧
    ∀ x y : ℝ, Real.sqrt |x| + Real.sqrt |y| < 1 →
      HasSum (fun p : ℕ × ℕ => ((Nat.choose (p.1 + p.2) p.1 : ℝ)) ^ 2 * x ^ p.1 * y ^ p.2)
        (1 / Real.sqrt (1 - 2 * x - 2 * y + x ^ 2 - 2 * x * y + y ^ 2)) := by sorry

end PhotonicLXEB
