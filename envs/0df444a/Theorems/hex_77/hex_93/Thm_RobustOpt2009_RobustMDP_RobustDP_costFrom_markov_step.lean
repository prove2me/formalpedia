-- Prove2me | Theorems.hex_77.hex_93.Thm_RobustOpt2009_RobustMDP_RobustDP_costFrom_markov_step
-- name    : RobustOpt2009.RobustMDP.RobustDP.costFrom_markov_step
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T00:41:27.003919+00:00
-- url     : https://prove2.me/theorems/77930dff-4c87-47ab-92fb-169f5fae6273
-- title:
--   Markov step of the forward expected cost
-- statement:
--   Fix a finite-horizon model with $n$ states, $m$ actions, horizon $N$, stage costs $c_t(i,a)$ and terminal costs $c_N(i)$. Fix a control $u$ and transition rows $p^a_{ti}$. Let $C_s(q)$ be the expected cost from stage $s$ when the state distribution at stage $s$ is the vector $q$. This cost is defined through the forward distributions $q_{t+1}(j)=\sum_i q_t(i)p^{u_t(i)}_{ti}(j)$.
--
--   1. If $s<N$, then
--   $$C_s(q)=\sum_i q(i)\,c_s(i,u_s(i))+C_{s+1}(q'),\qquad q'(j)=\sum_i q(i)\,p^{u_s(i)}_{si}(j).$$
--   2. If $s\ge N$, then $C_s(q)=\sum_i q(i)c_N(i)$.
--
--   This is the Markov property invoked in the proof of the robust Bellman recursion. The cost incurred after stage $s$ depends on the past only through the next distribution $q'$. It links the forward definition of expected cost to backward recursions.
--
--   **Formalization Note** The identity holds for arbitrary real vectors $q$ and arbitrary real rows; no probability constraints are needed.
-- source:
--   A. Ben-Tal, L. El Ghaoui, A. Nemirovski, Robust Optimization, Princeton Univ. Press 2009, Chapter 13, eq. (13.1.1)/(13.1.3) and the 'Markovian property' step in the proof of Theorem 13.3.1, p. 350-351. https://doi.org/10.1515/9781400831050

import Definitions.hex_4d.hex_1a.Def_RobustOpt2009_RobustMDP_Robust

namespace RobustOpt2009.RobustMDP.RobustDP

theorem costFrom_markov_step {n m N : ℕ} (D : Robust.Data n m N) (u : Robust.Control n m N)
    (P : Robust.Transition n m N) (q : Fin n → ℝ) :
    (∀ (s : ℕ) (hs : s < N), Robust.costFrom D u P s q =
      ∑ i, q i * D.cost ⟨s, hs⟩ i (u ⟨s, hs⟩ i) +
        Robust.costFrom D u P (s + 1) (fun j => ∑ i, q i * P ⟨s, hs⟩ i (u ⟨s, hs⟩ i) j)) ∧
    (∀ s : ℕ, N ≤ s → Robust.costFrom D u P s q = ∑ i, q i * D.terminal i) := by sorry

end RobustOpt2009.RobustMDP.RobustDP
