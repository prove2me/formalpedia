-- Prove2me | Theorems.hex_c8.hex_c5.Thm_MixedPB_exists_bos_outcome
-- name    : MixedPB.exists_bos_outcome
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:28:26.002025+00:00
-- url     : https://prove2.me/theorems/c8c55d3a-e59f-54ad-b230-7ba3e77f1537
-- title:
--   Adapted BOS always has an outcome (optimal $\rho/\alpha$ is attained)
-- statement:
--   The [adapted Method of Equal Shares with Bounded Overspending](p2m:definition/67e20ec8-5a6f-5783-b8cf-bac283ac8c28) of Appendix E is well defined. Whenever BOS does not stop, some project has an optimal $(\alpha,\rho)$, one that minimizes $\rho/\alpha$ over all $(\alpha,\rho)$-affordable projects that fit into the remaining budget. Consequently, BOS has an outcome on every input.
--
--   Let $I$ be a PB instance, $B\in\mathbb R$ a budget, $P_0\subseteq P$ a set of pre-selected projects, and $(b_i)_{i\in N}$ nonnegative initial voter budgets, for example the output of a pre-allocation method. Then there is an outcome $P^*$ of adapted BOS on $(I,B,b,P_0)$ with
--
--   1. $P_0\subseteq P^*$, and
--   2. $c(P^*)\le B$ whenever $c(P_0)\le B$.
--
--   The minimum is taken over a continuum of parameters $\alpha\in(0,1]$, so it is not obvious that it is attained. This theorem shows that it always is, so the rule as described in the paper (and in Papasotiropoulos et al. 2025) never gets stuck.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E, paragraph 'Method of Equal Shares with Bounded Overspending' ('In each iteration BOS adds the (alpha,rho)-affordable project that minimizes rho/alpha among all projects that fit into the remaining budget')

import Definitions.hex_67.hex_e2.Def_MixedPB_BOS

open MixedPB

namespace MixedPB

theorem exists_bos_outcome {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B : ℝ) (b : Fin n → ℝ) (hb : ∀ i, 0 ≤ b i) (P₀ : Finset P) :
    ∃ Pstar, IsBOSOutcome I B b P₀ Pstar ∧ P₀ ⊆ Pstar ∧
      (costSet I P₀ ≤ B → costSet I Pstar ≤ B) := by sorry

end MixedPB
