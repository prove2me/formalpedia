-- Prove2me | Theorems.hex_d5.hex_db.Thm_MixedPB_bos_equal_budgets_selection_criterion
-- name    : MixedPB.bos_equal_budgets_selection_criterion
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T07:03:48.77193+00:00
-- url     : https://prove2.me/theorems/d5dba941-59d7-5131-b7a8-f477bb55002c
-- title:
--   BOS with equal budgets maximizes $|N_p|\min(1,|N_p|\beta/c(p))$
-- statement:
--   When all voters hold the same budget $\beta>0$, BOS reduces to an explicit greedy criterion: it selects a fitting project maximizing
--   $$
--   F(r)\;=\;|N_r|\cdot\min\Big(1,\ \frac{|N_r|\,\beta}{c(r)}\Big).
--   $$
--
--   Let $S$ be the current selected set, and suppose BOS selects $p$ with parameters $(\alpha,\rho)$ whose ratio $\rho/\alpha$ is minimal among all projects fitting into the remaining budget and all their affordability parameters (Appendix E). Then every fitting project $q$ with at least one supporter satisfies
--   $$
--   |N_q|\min\Big(1,\frac{|N_q|\beta}{c(q)}\Big)\ \le\ |N_p|\min\Big(1,\frac{|N_p|\beta}{c(p)}\Big).
--   $$
--
--   The best ratio of a project $r$ under equal budgets is exactly $1/F(r)$. For fully fundable projects ($|N_r|\beta\ge c(r)$), $F(r)=|N_r|$, so BOS prefers support, like approval voting. For projects that are not fully fundable, the criterion $|N_r|^2\beta/c(r)$ also rewards cheapness. With unit costs this is the statement that BOS selects a maximum-support project.
--
--   **Formalization Note** The step is described by the hypotheses of the `step` constructor of `BOSRun`, with constant budgets `fun _ => β`. This is a corollary of `MixedPB.bos_equal_budgets_optimal_ratio`.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Appendix E (Method of Equal Shares with Bounded Overspending, selection by minimal rho/alpha, after Papasotiropoulos et al. 2025).

import Definitions.hex_67.hex_e2.Def_MixedPB_BOS
set_option autoImplicit false
open MixedPB

namespace MixedPB

theorem bos_equal_budgets_selection_criterion {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B : ℝ) (S : Finset P) (β : ℝ) (hβ : 0 < β) (p : P) (α ρ : ℝ)
    (hbos : BOSAffordable I (fun _ => β) p α ρ)
    (hmin : ∀ r α' ρ', AffordableAt I B S r → BOSAffordable I (fun _ => β) r α' ρ' →
      ρ / α ≤ ρ' / α') :
    ∀ q, AffordableAt I B S q → 0 < (supporters I q).card →
      (supporters I q).card * min 1 ((supporters I q).card * β / I.cost q) ≤
        (supporters I p).card * min 1 ((supporters I p).card * β / I.cost p) := by sorry

end MixedPB
