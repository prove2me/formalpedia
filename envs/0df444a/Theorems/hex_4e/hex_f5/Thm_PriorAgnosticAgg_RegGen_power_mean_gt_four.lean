-- Prove2me | Theorems.hex_4e.hex_f5.Thm_PriorAgnosticAgg_RegGen_power_mean_gt_four
-- name    : PriorAgnosticAgg.RegGen_power_mean_gt_four
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:40:25.461288+00:00
-- url     : https://prove2.me/theorems/4ef520ad-aeca-5005-afbb-c540c785350c
-- title:
--   Power means $M_p$ with $p>4$ are not general-minimax
-- statement:
--   **Power means with exponent $p>4$ are not general-minimax.** Let $R_{\mathrm{Gen}}(f)$ be the worst-case regret of an aggregation function $f$ over all binary-state information structures (Section 4.2). Its minimax value is $\tfrac14$ (Corollary 4.2). For the power mean
--   $$M_p(x_1,x_2)=\Bigl(\frac{x_1^p+x_2^p}{2}\Bigr)^{1/p}$$
--   we have
--   $$R_{\mathrm{Gen}}(M_p)>\tfrac14\qquad\text{for every }p>4 .$$
--
--   Together with $R_{\mathrm{Gen}}(M_p)=\tfrac14$ for $1\le p\le4$, this pins down the upper end of the general-minimax range of power means exactly: $M_p$ with $p\ge1$ is general-minimax if and only if $p\le4$.
--
--   **Formalization Note** Powers are real powers (`Real.rpow`).
-- source:
--   arXiv:2604.24517v2, Section 4.2 and Corollary 4.2 (p. 18-19): general information structures, minimax value 1/4

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegGen_power_mean_gt_four (p : ℝ) (hp : 4 < p) :
    ((1 / 4 : ℝ) : EReal) < RegGen.{u} (fun x₁ x₂ => ((x₁ ^ p + x₂ ^ p) / 2) ^ (1 / p)) := by sorry
end PriorAgnosticAgg
