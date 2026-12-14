-- Prove2me | Theorems.hex_4d.hex_ea.Thm_PerishableInventory_two_day_example
-- name    : PerishableInventory.two_day_example
-- status  : Proved
-- author  : @Ming Hu
-- created : 2026-11-25T02:19:45.860178+00:00
-- url     : https://prove2.me/theorems/4dea758a-1cdb-5498-889b-01712a4f21d0
-- title:
--   An example with two selling days: $C_1=16$ and $C_2=O=15$
-- statement:
--   Let the shelf life be $m=2$, let daily demand take the values $0,1,2$ with probabilities $1/4,1/2,1/4$, and let $(h,p,w)=(1,50,65)$. Then:
--
--   1. the one-period newsvendor cost is $B=1$;
--   2. every base stock $s\in[1,2]$ has long-run average cost $16$ per day, and the best base-stock cost is $C_1=16$;
--   3. the unrestricted optimum is $C^*=15$;
--   4. ordering one fresh unit each morning attains it: this policy requests $1$ when the store opens empty and $2$ when it opens with one unit left from the previous day, so it uses two targets, and its average cost is $15$. Hence $C_2=C^*=15$ and $C_1/C^*=16/15$.
--
--   Given $C_1=16$ and $B=1$, Theorem 1 implies only $C^*\ge16-15x_\star=10.726\ldots$ (the earlier factor $e/(e-1)$ gave $C^*\ge10.48$), below the actual optimum of $15$.
--
--   **Formalization Note** The demand law is the measure $\frac14\delta_0+\frac12\delta_1+\frac14\delta_2$. Base-stock costs are asserted in every demand environment `S`, since they do not depend on it. The last claim asserts that some demand environment carries an admissible policy whose targets are always $1$ or $2$ and whose average cost (from an empty store, as in `avgCost`) is $15$; together with $C^*=15$ it says that this two-target policy is optimal. $B$ is `nvCost μ 1 50`, $C_K$ is `menuCost μ 2 1 50 65 K` and $C^*$ is `optCost μ 2 1 50 65`.
-- source:
--   M. Hu (2026), A 1.543 Guarantee for Base-Stock Policies in Perishable Inventory Systems, working paper, SSRN 7826008 (https://papers.ssrn.com/sol3/papers.cfm?abstract_id=7826008), Section 4.5, "Two targets for an item with a two-day shelf life" and Figure 7, pp. 18-19, verified in Online Appendix B.6, pp. ec22-ec23.

import Mathlib
import Definitions.hex_44.hex_d0.Def_perishable_inventory_costs

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

namespace PerishableInventory

theorem two_day_example (μ : Measure ℝ)
    (hμ : μ = (1 / 4 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac 1 +
      (1 / 4 : ℝ≥0∞) • Measure.dirac 2) :
    nvCost μ 1 50 = 1 ∧
      (∀ (S : DemandEnv μ) (s : ℝ), s ∈ Set.Icc (1 : ℝ) 2 →
        avgCost S 2 1 50 65 (fun _ _ => s) = 16) ∧
      menuCost μ 2 1 50 65 1 = 16 ∧
      optCost μ 2 1 50 65 = 15 ∧
      menuCost μ 2 1 50 65 2 = 15 ∧
      ∃ (S : DemandEnv μ) (π : Policy S), (∀ t ω, π.y t ω = 1 ∨ π.y t ω = 2) ∧
        avgCost S 2 1 50 65 π.y = 15 := by sorry

end PerishableInventory
