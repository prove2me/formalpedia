-- Prove2me | Theorems.hex_9a.hex_a9.Thm_InterdepComplexity_optD_two_reachability
-- name    : InterdepComplexity.optD_two_reachability
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T02:31:37.880619+00:00
-- url     : https://prove2.me/theorems/9aa97d34-8c0f-566b-abd7-823bc02e7608
-- title:
--   Reachability form of $R^*_D$ for two agents (used by Proposition 4.10)
-- statement:
--   Let $n=2$, $k\ge 1$, and let $v_1,v_2:[k]^2\to\mathbb R_{>0}$ be positive value functions with performance ratios $\rho_i(s)=v_i(s)/\max_j v_j(s)$ and signal orderings $\sigma_i(s_{-i})=\{(s_i,s_i') : v_i(s_i,s_{-i})<v_i(s_i',s_{-i})\}$. Write $a\to^* b$ when the profile $b$ is reachable from the profile $a$ by zero or more arcs of the constraint graph of $x_1$ (p. 17/19: $(s_1,s_2)\to(s_1',s_2)$ when $v_1(s_1,s_2)<v_1(s_1',s_2)$, and $(s_1,s_2')\to(s_1,s_2)$ when $v_2(s_1,s_2)<v_2(s_1,s_2')$). Then the optimal deterministic ratio is
--
--   $$
--   R^*_D(v)=\max\Bigl(1,\ \max_{a\to^* b}\ \min\Bigl(\frac{v_1(a)}{v_2(a)},\ \frac{v_2(b)}{v_1(b)}\Bigr)\Bigr).
--   $$
--
--   This is the conflicting-pair formula $R^*_D=\max_{a\prec b}\min(1/\rho_2(a),1/\rho_1(b))$ of the proof of Theorem 1 (p. 22), rewritten with $1/\rho_2(a)=\max(1,v_1(a)/v_2(a))$ and $1/\rho_1(b)=\max(1,v_2(b)/v_1(b))$; allowing $a=b$ does not change the value because $\min(t,1/t)\le 1$. It is the form used by the $O(k^2\log k)$ algorithm of Proposition 4.10: compute, for each profile $b$, the largest ratio $v_1(a)/v_2(a)$ over the profiles $a$ that reach $b$ in the graph $DG(v)$ (Lemma 4.9).
--
--   **Formalization Note.** Agents $1,2$ are `0, 1 : Fin 2`; $\to^*$ is `Relation.ReflTransGen (arc (valueOrders v))`; the outer maximum is `sSup` of the finite nonempty set $\{1\}\cup\{\dots\}$.
-- source:
--   Loiseau, Mauras, Xu, Complexity of Auctions with Interdependence, arXiv:2603.18668v1, p. 19 (constraint graph, relation ≺), p. 20 (DG(v) paths = monotonicity constraints), p. 22 (proof of Theorem 1, formula for R*_D)

import Mathlib
import Definitions.hex_cf.hex_11.Def_InterdepComplexity_Model
import Definitions.hex_cf.hex_88.Def_InterdepComplexity_Ratios
import Definitions.hex_7c.hex_0c.Def_InterdepComplexity_TwoAgents
namespace InterdepComplexity

/-- **Reachability form of `R*_D` for two agents** (Loiseau, Mauras and Xu, Complexity of
Auctions with Interdependence, arXiv:2603.18668v1: the constraint graph and `≺` (p. 19), the
claim that a path in `DG(v)` from `s` to `s'` is exactly the constraint `x_1(s) ≤ x_1(s')` (p. 20),
and the formula `R*_D = max_{a ≺ b} min(1/ρ_2(a), 1/ρ_1(b))` in the proof of Theorem 1 (p. 22)).
For positive values, `R*_D(v) = max(1, max_{a →* b} min(v_1(a)/v_2(a), v_2(b)/v_1(b)))`, the inner
maximum over all pairs with `b` reachable from `a` by zero or more arcs (`a = b` allowed).

**Formalization Note.** Agents `1, 2` are `0, 1 : Fin 2`; `→*` is `Relation.ReflTransGen` of the
arc relation `arc` of the constraint graph; the maximum with `1` is the supremum of a finite
nonempty set. -/
theorem optD_two_reachability {k : ℕ} (hk : 0 < k) (v : Fin 2 → Profile 2 k → ℝ)
    (hv : ∀ i s, 0 < v i s) :
    optD (valueRatios v) (valueOrders v) =
      sSup ({1} ∪ {r | ∃ a b, Relation.ReflTransGen (arc (valueOrders v)) a b ∧
        r = min (v 0 a / v 1 a) (v 1 b / v 0 b)}) := by sorry

end InterdepComplexity
