-- Prove2me | Theorems.hex_83.hex_46.Thm_PriorAgnosticAgg_RegCI_known01_fAlpha_family_ge
-- name    : PriorAgnosticAgg.RegCI_known01_fAlpha_family_ge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:34:36.658667+00:00
-- url     : https://prove2.me/theorems/834609f5-113f-5448-a381-27dd8a25e21f
-- title:
--   Known $\{0,1\}$: $\inf_{\alpha\in[0,1]}R(f_\alpha)\ge0.02259$
-- statement:
--   **The log-odds family is essentially optimized by Proposition 3.5.** Let $f_\alpha$ be the log-odds aggregation function of Definition 3.1, and let $R_{\{0,1\}}(f)$ denote the worst-case expected squared regret of $f$ over all priors and all conditionally independent information structures on the known state space $\Theta=\{0,1\}$ (the benchmark of Proposition 3.5 and Figure 2). Then
--   $$\inf_{\alpha\in[0,1]}R_{\{0,1\}}(f_\alpha)\ \ge\ \frac{2259}{100000}=0.02259 .$$
--
--   Proposition 3.5 shows $R_{\{0,1\}}(f_{0.5168})\le0.022599$, so within the log-odds family the optimal worst-case regret lies in $[0.02259,\,0.022599]$. The choice $\alpha=0.5168$ is optimal up to $9\cdot10^{-6}$. The bound also exceeds the universal lower bound $\tfrac{5\sqrt5-11}{8}\approx0.022542$ of Arieli et al. (2018), which holds for every aggregator in this setting. So no $f_\alpha$ with $\alpha\in[0,1]$ attains the Arieli et al. bound, and the gap of about $5\cdot10^{-5}$ is intrinsic to the family.
--
--   **Formalization Note** The class is `fun I => I.IsCI ∧ I.θ₁ = 0 ∧ I.θ₂ = 1`, as in `proposition_3_5`; `Reg` is valued in `EReal`.
-- source:
--   arXiv:2604.24517v2, Definition 3.1, Proposition 3.5 and Figure 2 (known state space {0,1}); Arieli et al. (2018) bound (5√5−11)/8 quoted in Section 1

import Mathlib
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegCI_known01_fAlpha_family_ge :
    (((2259/100000 : ℝ)) : EReal) ≤
      ⨅ α ∈ Set.Icc (0:ℝ) 1, Reg.{u} (fAlpha α) (fun I => I.IsCI ∧ I.θ₁ = 0 ∧ I.θ₂ = 1) := by sorry
end PriorAgnosticAgg
