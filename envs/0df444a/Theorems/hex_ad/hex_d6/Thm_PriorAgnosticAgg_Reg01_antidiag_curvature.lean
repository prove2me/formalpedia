-- Prove2me | Theorems.hex_ad.hex_d6.Thm_PriorAgnosticAgg_Reg01_antidiag_curvature
-- name    : PriorAgnosticAgg.Reg01_antidiag_curvature
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T11:16:25.098061+00:00
-- url     : https://prove2.me/theorems/add63797-f0e7-538d-9242-dddbe95a09a6
-- title:
--   Curvature test (known states): minimax means satisfy $|f(\tfrac12-\varepsilon,\tfrac12+\varepsilon)-\tfrac12|\le3\varepsilon^2$
-- statement:
--   **Curvature test for minimax aggregators (known binary states).** Let $R_{\{0,1\}}(f)$ be the worst-case expected squared regret of $f$ over all information structures whose state values are known to be $\theta_1=0$, $\theta_2=1$ (the setting of Sections 3–4). Its minimax value is $\tfrac14$. Let $f$ be a symmetric aggregator, $f(x_1,x_2)=f(x_2,x_1)$, that is the identity on the diagonal, $f(x,x)=x$ for $x\in[0,1]$. If $R_{\{0,1\}}(f)\le\tfrac14$, then for every $|\varepsilon|\le\tfrac16$,
--   $$\Bigl|\,f\bigl(\tfrac12-\varepsilon,\tfrac12+\varepsilon\bigr)-\tfrac12\,\Bigr|\ \le\ 3\varepsilon^2 .$$
--
--   Every minimax mean therefore bends away from $\tfrac12$ along the anti-diagonal by at most $3\varepsilon^2$. The constant $3$ is sharp. The power mean $M_4$ and the exponential mean $\tfrac16\log\frac{e^{6x_1}+e^{6x_2}}2$ are both minimax and both have $f(\tfrac12\mp\varepsilon,\tfrac12\pm\varepsilon)=\tfrac12+3\varepsilon^2+O(\varepsilon^4)$. Their mirror images give the lower side. Since $R_{\{0,1\}}\le R_{\mathrm{Gen}}$, the same conclusion holds under $R_{\mathrm{Gen}}(f)\le\tfrac14$ ([general version](p2m:theorem/2bfe67df-13e5-5ee0-a282-4a6c876a5fce)). This one test explains the thresholds $p\le4$ for power means, $|k|\le6$ for exponential means and $p\ge-\tfrac12$ for Lehmer means.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19); parity lower-bound structures

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem Reg01_antidiag_curvature (f : ℝ → ℝ → ℝ)
    (hdiag : ∀ x ∈ Set.Icc (0:ℝ) 1, f x x = x) (hsym : ∀ x y, f x y = f y x)
    (hR : Reg.{u} f (fun I => I.θ₁ = 0 ∧ I.θ₂ = 1) ≤ ((1 / 4 : ℝ) : EReal)) (ε : ℝ) (hε : |ε| ≤ 1 / 6) :
    |f (1 / 2 - ε) (1 / 2 + ε) - 1 / 2| ≤ 3 * ε ^ 2 := by sorry
end PriorAgnosticAgg
