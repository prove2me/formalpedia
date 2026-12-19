-- Prove2me | Theorems.hex_88.hex_24.Thm_MixedPB_bos_ratio_lower_bound_by_supporter_money
-- name    : MixedPB.bos_ratio_lower_bound_by_supporter_money
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T06:06:36.904482+00:00
-- url     : https://prove2.me/theorems/882425a9-691a-5739-b7eb-097dbd3c8084
-- title:
--   BOS ratio lower bound $\rho/\alpha\ge 1/(|N_p|\min\{1,M/c(p)\})$
-- statement:
--   A lower bound on the BOS ratio $\rho/\alpha$ in terms of the supporters' total budget.
--
--   Let $b$ be a voter budget profile and $p$ a project with supporters $N_p$, cost $c(p)>0$ and supporter money $M=\sum_{i\in N_p}b_i$. Suppose $p$ is $(\alpha,\rho)$-affordable in the sense of BOS (Appendix E): $0<\alpha\le1$, $\rho\ge0$ and
--
--   $$
--   \alpha\,c(p)=\sum_{i\in N_p}\min\bigl(b_i,\ \alpha\rho\, c(p)\bigr).
--   $$
--
--   Then:
--
--   1. $M>0$;
--   2. $\alpha\le\min\{1,\ M/c(p)\}$;
--   3. the BOS ratio is bounded below:
--   $$
--   \frac{\rho}{\alpha}\ \ge\ \frac{1}{|N_p|\cdot\min\{1,\ M/c(p)\}} .
--   $$
--
--   The bound is attained when all supporters hold the same budget. It sharpens the bound $\rho/\alpha\ge\rho\ge 1/|N_p|$ of [the BOS ratio lemma](p2m:theorem/1ff374c7-1120-5d37-b5ea-9f8d11e85ad5). When the supporters are poor ($M<c(p)$), BOS can still buy $p$, but only at ratio at least $c(p)/(|N_p|\,M)$. This is the quantity that governs when BOS prefers a project of poor supporters (bought at $\alpha<1$, "bounded overspending") over a project of a well-funded group.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E (BOS paragraph: (alpha,rho)-affordability alpha c(p) = sum min(b_i, alpha rho c(p)), minimize rho/alpha); BOS from Papasotiropoulos et al., arXiv 2409.15005

import Definitions.hex_67.hex_e2.Def_MixedPB_BOS
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem bos_ratio_lower_bound_by_supporter_money {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (b : Fin n → ℝ) (p : P) (α ρ : ℝ) (h : BOSAffordable I b p α ρ) :
    0 < ∑ i ∈ supporters I p, b i ∧
    α ≤ min 1 ((∑ i ∈ supporters I p, b i) / I.cost p) ∧
    1 / ((supporters I p).card * min 1 ((∑ i ∈ supporters I p, b i) / I.cost p)) ≤ ρ / α := by sorry

end MixedPB
