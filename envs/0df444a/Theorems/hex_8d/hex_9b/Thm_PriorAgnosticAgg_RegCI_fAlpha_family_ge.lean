-- Prove2me | Theorems.hex_8d.hex_9b.Thm_PriorAgnosticAgg_RegCI_fAlpha_family_ge
-- name    : PriorAgnosticAgg.RegCI_fAlpha_family_ge
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:13:07.798437+00:00
-- url     : https://prove2.me/theorems/8d9b73dd-db8d-5b8d-84fa-f8327dc04f90
-- title:
--   $\inf_{\alpha\in[0,1]}R_{\mathrm{CI}}(f_\alpha)\ge0.02525$
-- statement:
--   **No log-odds aggregator beats regret $0.02525$ under conditional independence.** Let $f_\alpha$ be the log-odds aggregation function of Definition 3.1, $\operatorname{logit} f_\alpha(x_1,x_2)=\alpha(\operatorname{logit}x_1+\operatorname{logit}x_2)$, and let $R_{\mathrm{CI}}(f)$ be its worst-case expected squared regret over all conditionally independent information structures with states in $[0,1]$, as defined in Section 2. Then
--   $$\inf_{\alpha\in[0,1]} R_{\mathrm{CI}}(f_\alpha)\ \ge\ \frac{101}{4000}=0.02525 .$$
--
--   The paper's Figure 1 plots the worst-case regret of $f_\alpha$ against $\alpha$ numerically, and Theorem 3.2 shows that the best member, $\alpha=0.585$, has $R_{\mathrm{CI}}(f_{0.585})\le0.025512$. This theorem gives a rigorous floor for the whole family on the range $\alpha\in[0,1]$: tuning $\alpha$ can improve on $\alpha=0.585$ by at most about $2.6\cdot10^{-4}$. For comparison, Theorem 3.4 shows that every aggregator has $R_{\mathrm{CI}}\ge\tfrac{31}{1326}\approx0.023379$ (the dashed line in Figure 1); the present bound shows that on $\alpha\in[0,1]$ the log-odds family stays at least $0.02525-0.023379\approx1.9\cdot10^{-3}$ above that universal floor.
--
--   **Formalization Note** `RegCI f` is the platform's worst-case regret over conditionally independent instances, valued in `EReal`; the infimum is over `α ∈ Set.Icc 0 1`.
-- source:
--   arXiv:2604.24517v2, Definition 3.1, Figure 1 and Theorem 3.2

import Mathlib
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
universe u

namespace PriorAgnosticAgg
theorem RegCI_fAlpha_family_ge :
    (((101/4000 : ℝ)) : EReal) ≤ ⨅ α ∈ Set.Icc (0:ℝ) 1, RegCI.{u} (fAlpha α) := by sorry
end PriorAgnosticAgg
