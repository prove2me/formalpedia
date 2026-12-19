-- Prove2me | Theorems.hex_c9.hex_69.Thm_MixedPB_equal_split_greedy_first_violates_ejr_k_linear
-- name    : MixedPB.equal_split_greedy_first_violates_ejr_k_linear
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T16:08:13.17341+00:00
-- url     : https://prove2.me/theorems/c96950e6-1d87-5ec7-b3c2-6a0a421e6cd2
-- title:
--   Greedy then Equal-Split MES violates $\theta\alpha$-budget EJR up to $k$ for $\theta > \frac{4k+2}{4k+3}$
-- statement:
--   **Greedy followed by Equal-Split MES can violate $\theta\alpha$-budget EJR up to $k$ projects, for every $\theta>\frac{4k+2}{4k+3}$.**
--
--   Fix an integer $k\ge1$ and a real number $\theta>\frac{4k+2}{4k+3}$. There is a participatory budgeting instance $I$ with budget $B$, a Greedy budget $B_{\mathrm G}>0$, an MES budget $B_{\mathrm{MES}}\ge B_{\mathrm G}$ and an available budget share $\alpha$, with the following properties.
--
--   1. $P_0$ is an outcome of Greedy with budget $B_{\mathrm G}$, started from the empty set, with ties broken in favor of large projects.
--   2. The rule input is admissible: $0<B_{\mathrm{MES}}\le B$ and $c(P_0)\le B_{\mathrm{MES}}$. Moreover, $B_{\mathrm{MES}}=c(P_0)+\alpha B$.
--   3. $\pi$ is the Equal-Split pre-allocation of $P_0$, and $b$ is a pre-allocation profile for $(P_0,\alpha,\pi)$ (Definition 7).
--   4. $P^*$ is an outcome of MES with cost satisfaction, started from $P_0$ with budgets $b$, with ties broken in favor of large projects.
--   5. $P^*$ does **not** satisfy $\theta\alpha$-budget EJR up to $k$ projects (Definition 15).
--
--   Theorem 4 of the source gives a Greedy-first violation of $\alpha$-budget EJR up to $k$ projects for Equal-Split only when $k=1$. This statement covers every $k$, and also any factor $\theta>\frac{4k+2}{4k+3}<1$. By `MixedPB.equal_split_greedy_half_ejr_k`, the factor $\tfrac12$ is always safe. So the optimal available-share factor for Equal-Split after Greedy lies in $\bigl[\tfrac12,\frac{4k+2}{4k+3}\bigr]$.
--
--   **Formalization Note** The instance is that of `MixedPB.equal_split_greedy_min_share_ejr_k_violation_linear`, with $z$ additional voters who approve nothing. Every voter's endowment is $L$, and the average MES budget $\alpha B/n$ tends to $L$ as $z\to\infty$. Choosing $z\ge\frac{4k+1}{\theta-\frac{4k+2}{4k+3}}$ makes the group $\{j\}\cup\text{members}$ $\theta\alpha$-cohesive for the small projects. Both Greedy and MES pick the larger of the tied projects.
-- source:
--   Baychkov, Brill, Utke, Mixed Voting Rules for Participatory Budgeting, arXiv:2606.23320v2 (2026): Theorem 4 (thm:violations), Definitions 1, 7, 15; Method 3

import Definitions.hex_8f.hex_36.Def_MixedPB_EJRVariants
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_37.hex_f9.Def_MixedPB_MES

set_option autoImplicit false

namespace MixedPB

theorem equal_split_greedy_first_violates_ejr_k_linear (k : ℕ) (hk : 1 ≤ k) (θ : ℝ)
    (hθ : (4 * (k : ℝ) + 2) / (4 * (k : ℝ) + 3) < θ) :
    ∃ (n m : ℕ) (I : Instance n (Fin m)) (B_G B_MES α : ℝ)
      (P₀ Pstar : Finset (Fin m)) (π b : Fin n → ℝ),
      0 < B_G ∧ B_G ≤ B_MES ∧ IsLargeTieGreedyOutcome I B_G ∅ P₀ ∧
      AdmissibleRuleInput I B_MES P₀ ∧ B_MES = costSet I P₀ + α * I.budget ∧
      IsEqualSplitPayment I P₀ π ∧ IsPreallocationProfile I P₀ α π b ∧
      IsLargeTieMESOutcome I I.cost P₀ b Pstar ∧ ¬ EJRk I (θ * α) k Pstar := by sorry

end MixedPB
