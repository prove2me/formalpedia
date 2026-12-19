-- Prove2me | Theorems.hex_6e.hex_92.Thm_PriorAgnosticAgg_RegGen_power_mean_iff
-- name    : PriorAgnosticAgg.RegGen_power_mean_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:54:15.764202+00:00
-- url     : https://prove2.me/theorems/6e92d7b1-de4e-5c15-9245-b73ed075e5eb
-- title:
--   Power means: $R_{\mathrm{Gen}}(M_p)=1/4$ iff $-2\le p\le4$
-- statement:
--   **Exact general-minimax range of the power means.** Let $R_{\mathrm{Gen}}(f)$ be the worst-case regret of an aggregation function $f$ over all binary-state information structures (Section 4.2 of the source). By Corollary 4.2 its minimax value is $\tfrac14$, attained by the constant forecast $\tfrac12$.
--
--   For a real exponent $p$, let $M_p$ be the power mean of the two reports $x_1,x_2\in[0,1]$:
--   $$M_p(x_1,x_2)=\Bigl(\frac{x_1^p+x_2^p}{2}\Bigr)^{1/p}\quad(p\neq0),\qquad M_0(x_1,x_2)=\sqrt{x_1x_2}.$$
--   For $p<0$ we use the continuous extension: $M_p(x_1,x_2)=0$ when $x_1=0$ or $x_2=0$. Then
--   $$R_{\mathrm{Gen}}(M_p)=\tfrac14\iff -2\le p\le 4 .$$
--
--   The power means interpolate between $\min$ ($p\to-\infty$) and $\max$ ($p\to+\infty$), and both of those have worst-case regret above $\tfrac14$. The theorem locates the exact window of exponents for which the power mean is as robust as the trivial forecast on general structures. The window runs from the "negative quadratic" mean $M_{-2}$ through the harmonic, geometric, arithmetic, quadratic and cubic means to the quartic mean $M_4$. Both endpoints are sharp: for $p>4$ and $p<-2$ some information structure forces regret strictly above $\tfrac14$.
--
--   **Formalization Note.** The three cases $p=0$, $p>0$ and $p<0$ are written as one `if`-expression. The $p<0$ branch sets the value $0$ on the boundary, which differs from Lean's convention $0^{p}=0$ for negative real powers.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures, minimax value 1/4

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_power_mean_iff (p : ℝ) :
    RegGen.{u} (fun x₁ x₂ =>
        if p = 0 then Real.sqrt (x₁ * x₂)
        else if 0 < p then ((x₁ ^ p + x₂ ^ p) / 2) ^ (1 / p)
        else if 0 < x₁ ∧ 0 < x₂ then ((x₁ ^ p + x₂ ^ p) / 2) ^ (1 / p) else 0)
      = ((1 / 4 : ℝ) : EReal) ↔ -2 ≤ p ∧ p ≤ 4 := by sorry
end PriorAgnosticAgg
