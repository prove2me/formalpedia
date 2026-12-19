-- Prove2me | Theorems.hex_54.hex_cc.Thm_MixedPB_mes_invariant_under_change_of_currency
-- name    : MixedPB.mes_invariant_under_change_of_currency
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T08:44:13.629395+00:00
-- url     : https://prove2.me/theorems/54cc1858-80c1-5773-8c52-cc6e30e32d0c
-- title:
--   MES is invariant under a change of currency
-- statement:
--   Let $I$ and $I'$ be two participatory budgeting instances on the same voters and projects with the same approval ballots and costs $c'(p)=s\,c(p)$ for a common factor $s>0$ (a change of currency). Fix a pre-selected set $P_0$, initial voter budgets $(b_i)_{i\in N}$ and a set $T$.
--
--   1. For every satisfaction function $\mu$, $T$ is an outcome of MES on $I'$ with satisfaction $s\mu$ and initial budgets $(s\,b_i)_i$, started from $P_0$, if and only if $T$ is an outcome of MES on $I$ with satisfaction $\mu$ and budgets $(b_i)_i$ from $P_0$.
--   2. In particular, for **cost satisfaction** (where $\mu=c$ and $\mu'=c'=s\,c$), $T$ is an MES outcome on $I'$ with budgets $(s\,b_i)_i$ if and only if it is one on $I$ with budgets $(b_i)_i$.
--
--   Both equivalences hold for every tie-breaking. Measuring all money (costs and voter budgets) in another currency therefore does not change MES. The rates $\rho(p)$ are unchanged, and every remaining budget along the run is multiplied by $s$.
--
--   **Formalization Note** The instances are related by `I'.approvals = I.approvals` and `∀ p, I'.cost p = s * I.cost p`. Outcomes are `IsMESOutcome` (general $\mu$) and `IsCostMESOutcome` (cost satisfaction), which retain all tie-breakings.
-- source:
--   Mixed Voting Rules for Participatory Budgeting (Baychkov, Brill, Utke), arXiv 2606.23320v2, Section 2 (Method of Equal Shares, cost satisfaction) and Section 7.2 (MES for general satisfaction functions).

import Definitions.hex_37.hex_f9.Def_MixedPB_MES

namespace MixedPB

theorem mes_invariant_under_change_of_currency {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I I' : Instance n P) (s : ℝ) (hs : 0 < s) (happ : I'.approvals = I.approvals)
    (hcost : ∀ p, I'.cost p = s * I.cost p) (P₀ : Finset P) (b : Fin n → ℝ) (T : Finset P) :
    (∀ μ : P → ℝ, IsMESOutcome I' (fun q => s * μ q) P₀ (fun i => s * b i) T ↔
      IsMESOutcome I μ P₀ b T) ∧
    (IsCostMESOutcome I' P₀ (fun i => s * b i) T ↔ IsCostMESOutcome I P₀ b T) := by sorry

end MixedPB
