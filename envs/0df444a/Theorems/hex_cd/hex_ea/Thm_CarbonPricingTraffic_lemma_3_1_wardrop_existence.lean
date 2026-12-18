-- Prove2me | Theorems.hex_cd.hex_ea.Thm_CarbonPricingTraffic_lemma_3_1_wardrop_existence
-- name    : CarbonPricingTraffic.lemma_3_1_wardrop_existence
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T01:33:07.384386+00:00
-- url     : https://prove2.me/theorems/cdeac8a7-9666-5324-add7-86ee7a16f0f2
-- title:
--   Existence of Wardrop equilibria for continuous costs (Browder)
-- statement:
--   Let $F=\{x\in\mathbb R^{\mathcal P}_{\ge0}:\sum_{p\in\mathcal P_i}x_{i,p}=d_i\ \text{for all } i\in I\}$ be the set of feasible flows of a routing instance with finitely many commodities $I$, finitely many paths $\mathcal P_i$ per commodity, and demands $d_i>0$. Let $c:F\to\mathbb R^{\mathcal P}$ be a cost function that is continuous on $F$. Then there is a feasible flow $x\in F$ solving the variational inequality
--   $$
--   \langle c(x),\,y-x\rangle\ \ge\ 0\qquad\text{for all }y\in F, \tag{VI}
--   $$
--   and this $x$ is a Wardrop equilibrium with respect to $c$: for every commodity $i$ and paths $p,q\in\mathcal P_i$, $x_{i,p}>0$ implies $c_{i,p}(x)\le c_{i,q}(x)$.
--
--   This is the existence statement of Section 3.1, which the paper derives from Browder's theorem for variational inequalities on compact convex sets. It guarantees $\mathrm{WE}(\lambda)\neq\emptyset$ for every price vector $\lambda$ whenever travel times and externality functions are continuous.
--
--   **Formalization Note** A flow is a function on the sigma type of commodity–path pairs, and the inner product is written as a finite sum $\sum_{(i,p)}c_{i,p}(x)\,y_{i,p}$.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, Section 3.1, p. 10 (paragraph after Lemma 3.1, citing Browder, Theorem 2)

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model

namespace CarbonPricingTraffic

/-- **Existence of Wardrop equilibria** (Griesbach, Harks, Klimm, Markl and Warode, Carbon
Pricing in Traffic Networks, arXiv:2508.09280v2, Section 3.1, p. 10, paragraph after Lemma 3.1).
For every cost function `c : F → ℝ^P` that is continuous on the set `F` of feasible flows, the
variational inequality (VI) has a solution `x ∈ F`, i.e. `⟨c(x), y - x⟩ ≥ 0` for all `y ∈ F`, and
any such solution is a Wardrop equilibrium with respect to `c`. -/
theorem lemma_3_1_wardrop_existence (N : Inst) (c : N.Flow → N.Flow)
    (hc : ContinuousOn c N.feasible) :
    ∃ x ∈ N.feasible, (∀ y ∈ N.feasible, ∑ ip, c x ip * x ip ≤ ∑ ip, c x ip * y ip) ∧
      N.IsWardrop c x := by sorry

end CarbonPricingTraffic
