-- Prove2me | Theorems.hex_72.hex_bf.Thm_InterdepComplexity_equation_11_cost
-- name    : InterdepComplexity.equation_11_cost
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T16:15:48.718826+00:00
-- url     : https://prove2.me/theorems/72bfba2a-ba57-57eb-b15a-7283a92a5c94
-- title:
--   Cost analogue of eq. (11): the SaP$_c$ allocation is truthful with $R_C\le\alpha$
-- statement:
--   The cost-setting counterpart of eq. (11): the explicit allocation of the Small-as-Possible algorithm SaP$_c$ (Algorithm 3), for $n=2$.
--
--   Let $c_1,c_2>0$ be cost functions of two agents with $k$ signals. Let $\rho$ be the induced cost ratios, $\rho_i(s)=\min_jc_j(s)/c_i(s)$, let $\sigma$ be the induced signal orders, and let $\alpha\ge1$. Suppose there is no $\alpha$-cost conflict pair, i.e.
--
--   $$
--   f\Bigl(\frac1{\rho_2(a)},\frac1{\rho_1(b)}\Bigr)\le\alpha\qquad\text{for all } a\prec b,
--   $$
--
--   where $f(u,v)=\frac{uv-1}{u+v-2}$ is the conflict function. Define
--
--   $$
--   x_1(s)=\max\Bigl(\{0\}\cup\Bigl\{\frac{1/\rho_2(c)-\alpha}{1/\rho_2(c)-1}: c=s\ \text{or}\ c\prec s,\ \rho_2(c)\ne1\Bigr\}\Bigr),\qquad x_2=1-x_1 .
--   $$
--
--   Then:
--
--   1. $x$ lies in the truthful polytope $T(\sigma)$;
--   2. its cost approximation ratio satisfies
--   $$
--   R_C(\rho,x)=\max_s\Bigl(\frac{x_1(s)}{\rho_1(s)}+\frac{x_2(s)}{\rho_2(s)}\Bigr)\le\alpha .
--   $$
--
--   This is the "if" direction of Lemma 4.15 in the cost setting, with an explicit mechanism.
--
--   **Formalization Note.** The allocation is `sapAllocC` from the definition `InterdepComplexity_SaPCost`.
-- source:
--   Loiseau, Mauras and Xu, Complexity of Auctions with Interdependence, arXiv:2603.18668v1, Algorithm 3 (SaP_c, p. 24) and proof of Lemma 4.15 (cost case), pp. 24-26 (PDF 25-27)

import Mathlib
import Definitions.hex_cf.hex_11.Def_InterdepComplexity_Model
import Definitions.hex_cf.hex_88.Def_InterdepComplexity_Ratios
import Definitions.hex_7c.hex_0c.Def_InterdepComplexity_TwoAgents
import Definitions.hex_d3.hex_5d.Def_InterdepComplexity_SaPCost

namespace InterdepComplexity

theorem equation_11_cost {k : ℕ} (c : Fin 2 → Profile 2 k → ℝ) (hc : ∀ i s, 0 < c i s)
    (α : ℝ) (hα : 1 ≤ α)
    (hno : ∀ a b, ¬ IsCostConflictPair (costRatios c) (costOrders c) α a b) :
    sapAllocC α (costRatios c) (costOrders c) ∈ truthfulPolytope (costOrders c) ∧
    ratioC (costRatios c) (sapAllocC α (costRatios c) (costOrders c)) ≤ α := by sorry

end InterdepComplexity
