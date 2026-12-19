-- Prove2me | Theorems.hex_86.hex_c8.Thm_PriorAgnosticAgg_RegGen_power_mean_lt_neg_two
-- name    : PriorAgnosticAgg.RegGen_power_mean_lt_neg_two
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:47:12.082239+00:00
-- url     : https://prove2.me/theorems/86c8e28e-417c-5488-a2c9-bf234a0d82bf
-- title:
--   Power means $M_p$ with $p<-2$ are not general-minimax
-- statement:
--   **Power means with exponent $p<-2$ are not general-minimax.** Let $R_{\mathrm{Gen}}(f)$ be the worst-case regret of an aggregation function $f$ over all binary-state information structures (Section 4.2). Its minimax value is $\tfrac14$ (Corollary 4.2). For the power mean
--   $$M_p(x_1,x_2)=\Bigl(\frac{x_1^p+x_2^p}{2}\Bigr)^{1/p}$$
--   we have
--   $$R_{\mathrm{Gen}}(M_p)>\tfrac14\qquad\text{for every }p<-2 .$$
--
--   Together with $R_{\mathrm{Gen}}(M_p)=\tfrac14$ for $-2\le p\le-1$, and the matching upper cutoff $p=4$, this shows that the general-minimax range of power means has endpoints exactly $-2$ and $4$.
--
--   **Formalization Note** Powers are real powers (`Real.rpow`). The witnesses use only reports in $(0,1)$, so Lean's convention $0^p=0$ for negative $p$ plays no role.
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures, minimax value 1/4

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_power_mean_lt_neg_two (p : ℝ) (hp : p < -2) :
    ((1 / 4 : ℝ) : EReal) < RegGen.{u} (fun x₁ x₂ => ((x₁ ^ p + x₂ ^ p) / 2) ^ (1 / p)) := by sorry
end PriorAgnosticAgg
