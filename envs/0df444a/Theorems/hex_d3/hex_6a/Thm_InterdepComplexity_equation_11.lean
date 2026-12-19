-- Prove2me | Theorems.hex_d3.hex_6a.Thm_InterdepComplexity_equation_11
-- name    : InterdepComplexity.equation_11
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T16:10:49.875003+00:00
-- url     : https://prove2.me/theorems/d36a518c-c218-5657-b088-fc017075a618
-- title:
--   Eq. (11): the SaP allocation is truthful with $R_V\le\alpha$
-- statement:
--   Equation (11): the explicit allocation of the Small-as-Possible algorithm SaP$_v$ (Algorithm 2), from the proof of Lemma 4.15, value setting, $n=2$.
--
--   Let $v_1,v_2>0$ be value functions of two agents with $k$ signals. Let $\rho$ be the induced ratios, $\sigma$ the induced signal orders, $\prec$ the relation of the constraint graph, and $\alpha\ge1$. Suppose that there is no $\alpha$-value conflict pair, i.e.
--
--   $$
--   \frac{1}{f\bigl(\rho_2(a),\rho_1(b)\bigr)}\le\alpha\qquad\text{for all } a\prec b .
--   $$
--
--   Define
--
--   $$
--   x_1(s)=\max\Bigl(\{0\}\cup\{\mathrm{lp}(c): c=s\ \text{or}\ c\prec s,\ \rho_2(c)\neq1\}\Bigr),\qquad x_2(s)=1-x_1(s),
--   \qquad \mathrm{lp}(c)=\frac{1/\alpha-\rho_2(c)}{1-\rho_2(c)} .
--   $$
--
--   Then:
--
--   1. $x$ lies in the truthful polytope $T(\sigma)$: its entries are nonnegative, $x_1+x_2=1$, and $x$ satisfies the monotonicity constraints of $\sigma$;
--   2. its value approximation ratio satisfies $R_V(\rho,x)\le\alpha$.
--
--   This is the "if" direction of Lemma 4.15 for the value setting, with an explicit optimal-type mechanism. Taking $\alpha=R^*_V$ gives a closed form of an optimal randomized mechanism.
--
--   **Formalization Note.** The allocation is `sapAlloc` from the definition `InterdepComplexity_SaP`, and its first coordinate is `sapV`, eq. (11). The interval ends use the corrected eqs. (6)–(7); see `equations_6_9`.
-- source:
--   Loiseau, Mauras and Xu, Complexity of Auctions with Interdependence, arXiv:2603.18668v1, proof of Lemma 4.15 (value setting), eqs. (6)-(11) and Algorithm 2, pp. 24-26 (PDF 25-27)

import Mathlib
import Definitions.hex_cf.hex_11.Def_InterdepComplexity_Model
import Definitions.hex_cf.hex_88.Def_InterdepComplexity_Ratios
import Definitions.hex_7c.hex_0c.Def_InterdepComplexity_TwoAgents
import Definitions.hex_6b.hex_27.Def_InterdepComplexity_SaP

namespace InterdepComplexity

theorem equation_11 {k : ℕ} (v : Fin 2 → Profile 2 k → ℝ) (hv : ∀ i s, 0 < v i s)
    (α : ℝ) (hα : 1 ≤ α)
    (hno : ∀ a b, ¬ IsValueConflictPair (valueRatios v) (valueOrders v) α a b) :
    sapAlloc α (valueRatios v) (valueOrders v) ∈ truthfulPolytope (valueOrders v) ∧
    ratioV (valueRatios v) (sapAlloc α (valueRatios v) (valueOrders v)) ≤ α := by sorry

end InterdepComplexity
