-- Prove2me | Theorems.hex_68.hex_d5.Thm_PriorAgnosticAgg_binRegret_fAlpha_family_ge
-- name    : PriorAgnosticAgg.binRegret_fAlpha_family_ge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:13:05.43049+00:00
-- url     : https://prove2.me/theorems/68d5b58d-1c5e-53cb-8bf3-043e97b9008e
-- title:
--   One CI instance gives every $f_\alpha$, $\alpha\in[0,1]$, regret at least $0.02525$
-- statement:
--   **A single binary-signal instance that defeats every log-odds aggregator with $\alpha\in[0,1]$.** Let $f_\alpha$ be the log-odds aggregation function of Definition 3.1,
--   $$\operatorname{logit} f_\alpha(x_1,x_2)=\alpha\operatorname{logit}x_1+\alpha\operatorname{logit}x_2 .$$
--   Consider the conditionally independent binary-signal instance with state values $\theta\in\{\tfrac15,1\}$, $\Pr[\theta=1]=\tfrac35$, and two experts whose signals are high with probability $u=\tfrac{15}{62}$ in the low state and $v=1$ in the high state. A high signal leads to the report $\tfrac89$ and a low signal to the report $\tfrac15$. Then, for every $\alpha\in[0,1]$, the expected squared regret of $f_\alpha$ on this instance satisfies
--   $$\mathrm{binRegret}\bigl(f_\alpha;\ \tfrac15,1,\tfrac35,\tfrac{15}{62},1,\tfrac{15}{62},1\bigr)\ \ge\ \frac{101}{4000}=0.02525 .$$
--
--   Writing $s=2^\alpha\in[1,2]$, the regret equals
--   $$\tfrac{5991}{9610}\Bigl(\tfrac{s^6}{s^6+1}-\tfrac{1937}{1997}\Bigr)^2+\tfrac{141}{961}\Bigl(\tfrac{s}{s+1}-\tfrac15\Bigr)^2+\tfrac{2209}{9610}\Bigl(\tfrac{1}{1+s^4}-\tfrac15\Bigr)^2,$$
--   whose minimum over $s\in[1,2]$ is about $0.025285$. The instance trades off the three report profiles: aggregating two high reports wants a large $\alpha$, while the mixed and the double-low profiles want a small one.
--
--   This instance witnesses the lower-bound side of Figure 1: the log-odds family cannot do much better than its best member, $\alpha=0.585$, whose worst-case regret Theorem 3.2 bounds by $0.025512$.
--
--   **Formalization Note** `binRegret f θ₁ θ₂ λ u₁ v₁ u₂ v₂` is the platform's closed form for the regret of a conditionally independent binary-signal instance.
-- source:
--   arXiv:2604.24517v2, Definition 3.1, Figure 1 and Theorem 3.2; binary-signal regret formula of Section 3

import Mathlib
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret

namespace PriorAgnosticAgg
theorem binRegret_fAlpha_family_ge (α : ℝ) (hα : α ∈ Set.Icc (0:ℝ) 1) :
    (101/4000:ℝ) ≤ binRegret (fAlpha α) (1/5) 1 (3/5) (15/62) 1 (15/62) 1 := by sorry
end PriorAgnosticAgg
