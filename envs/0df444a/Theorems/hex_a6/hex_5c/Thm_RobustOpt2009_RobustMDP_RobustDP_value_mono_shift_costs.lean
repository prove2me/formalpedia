-- Prove2me | Theorems.hex_a6.hex_5c.Thm_RobustOpt2009_RobustMDP_RobustDP_value_mono_shift_costs
-- name    : RobustOpt2009.RobustMDP.RobustDP.value_mono_shift_costs
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T00:30:44.983903+00:00
-- url     : https://prove2.me/theorems/a65c5671-9321-5837-8b08-94ef245d11ca
-- title:
--   Robust Bellman values: monotone in costs, $v'_t=v_t+\kappa$ under terminal shift
-- statement:
--   The robust Bellman recursion is monotone in the cost data and translation-equivariant in the terminal cost.
--
--   Let $\mathcal M$ and $\mathcal M'$ be two finite-horizon robust Markov decision models with $n$ states, a nonempty finite set of $m$ actions and horizon $N$. They share the same uncertainty sets $\mathcal P_t(i,a)$ (nonempty, closed, inside the probability simplex). Let $v_t$ and $v'_t$ be their robust Bellman recursions (13.3.1).
--
--   1. **Monotonicity.** If $c_t(i,a)\le c'_t(i,a)$ for all $t<N$, $i$, $a$, and $c_N(i)\le c'_N(i)$ for all $i$, then $v_t\le v'_t$ componentwise for every stage $t$.
--   2. **Translation.** If the stage costs coincide and $c'_N=c_N+\kappa$ for a constant $\kappa\in\mathbb R$, then for every stage $t$ and state $i$,
--   $$
--   v'_t(i)=v_t(i)+\kappa .
--   $$
--
--   These two properties make the robust Bellman operator a monotone, constant-additive, and hence sup-norm nonexpansive, map on value functions. The second property uses that the transition rows are probability vectors, so $p^\top(v+\kappa\mathbf 1)=p^\top v+\kappa$. For instance, adding a constant penalty to every terminal state changes the optimal robust cost $\psi_N=q_0^\top v_0$ of Theorem 13.3.1 by exactly that constant and leaves the optimal policy (13.3.2) unchanged.
--
--   **Formalization Note.** Equality of stage costs is equality of the functions `M'.cost = M.cost`. The terminal shift is stated pointwise.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Theorem 13.3.1, backward recursion (13.3.1) initialized with v_N = c_N, p. 350 (properties of the recursion as a map of the cost data). https://doi.org/10.1515/9781400831050

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RobustOpt2009.RobustMDP.RobustDP

theorem value_mono_shift_costs {n m N : ℕ} [Nonempty (Fin m)] (M M' : Robust.Model n m N)
    (hrows : M'.rows = M.rows) :
    ((∀ t i a, M.cost t i a ≤ M'.cost t i a) → (∀ i, M.terminal i ≤ M'.terminal i) →
      ∀ t : ℕ, Robust.robustValue M t ≤ Robust.robustValue M' t) ∧
    (∀ κ : ℝ, M'.cost = M.cost → (∀ i, M'.terminal i = M.terminal i + κ) →
      ∀ (t : ℕ) (i : Fin n), Robust.robustValue M' t i = Robust.robustValue M t i + κ) := by sorry

end RobustOpt2009.RobustMDP.RobustDP
