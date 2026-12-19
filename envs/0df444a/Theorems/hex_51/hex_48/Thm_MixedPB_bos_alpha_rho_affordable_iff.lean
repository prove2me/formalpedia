-- Prove2me | Theorems.hex_51.hex_48.Thm_MixedPB_bos_alpha_rho_affordable_iff
-- name    : MixedPB.bos_alpha_rho_affordable_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T18:48:29.161487+00:00
-- url     : https://prove2.me/theorems/5148f82b-1748-50f6-8d0b-c6b1a76c2a36
-- title:
--   BOS: existence of an affordability rate iff supporters cover the fraction
-- statement:
--   A characterization of **$(\alpha,\rho)$-affordability** in the Method of Equal Shares with Bounded Overspending (BOS), as described in Appendix E.
--
--   Let $I$ be a participatory budgeting instance, let $b_i\ge 0$ be the current budgets of the voters, and let $p$ be a project with supporter set $N_p$ and cost $c(p)>0$. For $\alpha>0$, the project $p$ is $(\alpha,\rho)$-affordable if
--
--   $$
--   \alpha\cdot c(p)=\sum_{i\in N_p}\min\bigl(b_i,\;\alpha\cdot\rho\cdot c(p)\bigr).
--   $$
--
--   Then there exists $\rho\ge 0$ such that $p$ is $(\alpha,\rho)$-affordable if and only if
--
--   $$
--   \alpha\cdot c(p)\le\sum_{i\in N_p} b_i .
--   $$
--
--   In words, the supporters of $p$ can be "offered" to pay the fraction $\alpha$ of $p$'s cost exactly when their remaining budgets together cover $\alpha\,c(p)$. For $\alpha=1$ this is the usual affordability condition of MES. The result describes the set of $\alpha$ over which BOS minimizes $\rho/\alpha$.
--
--   **Formalization Note** Voter budgets are an arbitrary nonnegative function `b : Fin n → ℝ`, so the statement applies at every iteration of BOS, including when initial budgets come from a pre-allocation method.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), Appendix E, PDF p. 33 (Method of Equal Shares with Bounded Overspending: (alpha,rho)-affordability alpha c(p) = sum_{N_p} min(b_i, alpha rho c(p)))

import Definitions.hex_83.hex_31.Def_MixedPB_Instance
import Mathlib.Topology.Order.IntermediateValue

set_option autoImplicit false

namespace MixedPB

theorem bos_alpha_rho_affordable_iff {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (b : Fin n → ℝ) (hb : ∀ i, 0 ≤ b i) (p : P) (α : ℝ) (hα : 0 < α) :
    (∃ ρ : ℝ, 0 ≤ ρ ∧ α * I.cost p = ∑ i ∈ supporters I p, min (b i) (α * ρ * I.cost p)) ↔
      α * I.cost p ≤ ∑ i ∈ supporters I p, b i := by sorry

end MixedPB
