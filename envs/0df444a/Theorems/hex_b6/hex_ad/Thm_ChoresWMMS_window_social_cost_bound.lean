-- Prove2me | Theorems.hex_b6.hex_ad.Thm_ChoresWMMS_window_social_cost_bound
-- name    : ChoresWMMS.window_social_cost_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:12:25.921989+00:00
-- url     : https://prove2.me/theorems/b6ad7061-d122-5797-b22e-3313d5d70c9b
-- title:
--   Social cost of rounds $[h_1,h_2]$ is at most $v_a([h_1,h_2])$ for any agent $a$ active throughout
-- statement:
--   This formalizes the observation behind the first upper bound on $\mathrm{sc}^{h-1}(N)$ in Section 4.2 (p. 11): "Since the algorithm tries to allocate items to whoever values them the least, for each item $e\in[1,d_{r_2}]$, it is allocated to an agent whose cost of $e$ is at most $v_{r_1}(e)$. As a consequence, the social cost incurred by allocating $[1,d_{r_2}]$ to agents is upper bounded by $v_{r_1}([1,d_{r_2}])$. Similarly, the social cost of the items in $[d_{r_i}+1,d_{r_{i+1}}]$ can be bounded by $v_{r_i}([d_{r_i}+1,d_{r_{i+1}}])$."
--
--   Let $\mathrm{sc}^h(N)=\sum_{b\in N}v_b(A^h_b)$ be the total cost of all agents after round $h$ of Algorithm 1 (with any tie-breaking). Then:
--
--   1. the social cost is the sum, over the allocated items among the first $h$, of the cost to the receiving agent:
--   $$
--   \mathrm{sc}^h(N)=\sum_{g\le h,\ e_g\text{ allocated to }b}v_b(e_g);
--   $$
--   2. if an agent $a$ is active in every round $g\in[h_1,h_2]$ (i.e. $a\in N_g$), then the social cost incurred in these rounds is at most $a$'s cost for these items:
--   $$
--   \mathrm{sc}^{h_2}(N)-\mathrm{sc}^{h_1-1}(N)\ \le\ v_a([h_1,h_2]) .
--   $$
--
--   Item 2, applied to each delegating agent $a_{r_i}$ on its interval $[d_{r_i}+1,d_{r_{i+1}}]$ and summed, gives the bound
--   $$
--   \mathrm{sc}^{h-1}(N)\le v_{r_1}([1,d_{r_2}])+v_{r_2}([d_{r_2}+1,d_{r_3}])+\dots+v_{r_t}([d_{r_t}+1,h-1]).
--   $$
--
--   **Formalization Note** `own e = some b` records that $e$ went to $b$ (`none` if it stayed unallocated), and the receiving cost is `(own e).elim 0 (fun b => I.v b e)`. Rounds are 1-based: $e_g$ is `e : Fin m` with $g=$ `e.val + 1`. The only assumption is that `own` is a run of Algorithm 1 (`IsAlgorithm1Run`), i.e. each item goes to an active agent of minimum cost.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 4.2, p. 11: 'Since the algorithm tries to allocate items to whoever values them the least, for each item e in [1, d_{r2}], it is allocated to an agent whose cost of e is at most v_{r1}(e). As a consequence, the social cost incurred by allocating [1, d_{r2}] to agents is upper bounded by v_{r1}([1, d_{r2}]). Similarly, the social cost of the items in [d_{ri}+1, d_{ri+1}] can be bounded by v_{ri}([d_{ri}+1, d_{ri+1}]).'

import Definitions.hex_96.hex_97.Def_ChoresWMMS_Alg

namespace ChoresWMMS

open Finset

theorem window_social_cost_bound {n m : ℕ} (I : Instance (Fin n) (Fin m))
    (own : Fin m → Option (Fin n)) (hrun : IsAlgorithm1Run I own) :
    (∀ h : ℕ, socialCost I own h univ =
      ∑ e ∈ univ.filter (fun e : Fin m => e.val + 1 ≤ h), (own e).elim 0 (fun b => I.v b e)) ∧
    ∀ (a : Fin n) (h₁ h₂ : ℕ), 1 ≤ h₁ → h₁ ≤ h₂ + 1 →
      (∀ e ∈ itemInterval (m := m) h₁ h₂, a ∈ activeSet I own e) →
      socialCost I own h₂ univ - socialCost I own (h₁ - 1) univ ≤
        I.cost a (itemInterval h₁ h₂) := by sorry

end ChoresWMMS
