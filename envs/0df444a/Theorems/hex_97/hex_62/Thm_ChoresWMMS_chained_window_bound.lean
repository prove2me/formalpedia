-- Prove2me | Theorems.hex_97.hex_62.Thm_ChoresWMMS_chained_window_bound
-- name    : ChoresWMMS.chained_window_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:44:01.183482+00:00
-- url     : https://prove2.me/theorems/9762bc9f-3499-5ed8-8bca-ff5be2ea092e
-- title:
--   Claim 5: $sc^{h-1}(N)\le v_{r_1}([1,d_{r_2}])+\dots+v_{r_t}([d_{r_t}+1,h-1])$
-- statement:
--   This is the first upper bound on the social cost in the proof of Claim 5 (Section 4.2, p. 11):
--
--   $$
--   sc^{h-1}(N)\le v_{r_1}([1,d_{r_2}])+v_{r_2}([d_{r_2}+1,d_{r_3}])+\dots+v_{r_t}([d_{r_t}+1,h-1]),
--   $$
--
--   stated for an arbitrary chain of consecutive windows.
--
--   Consider any run of Algorithm 1, and let $sc^{H}(N)$ be the total cost of all bundles after the first $H$ rounds. Let $0=c_0\le c_1\le\dots\le c_t$ be integers, and let $a_0,\dots,a_{t-1}$ be agents such that, for every $i<t$, agent $a_i$ is active, that is $a_i\in N_h$, in the round of every item of the window $[c_i+1,c_{i+1}]$. Then
--
--   $$
--   sc^{c_t}(N)\;\le\;\sum_{i=0}^{t-1} v_{a_i}\bigl([c_i+1,c_{i+1}]\bigr).
--   $$
--
--   The reason is that the algorithm gives each item to an active agent with the smallest cost for it, so allocating the items of a window costs at most what the agent active throughout the window would pay. Taking $c_i=d_{r_{i+1}}$ for the delegating agents and $c_t=h-1$ gives the displayed bound, the starting point for the refined bound (1).
--
--   **Formalization Note** Windows are `itemInterval (c i + 1) (c (i + 1))` with 1-based item indices. $sc^H(N)$ is `socialCost I own H univ`, and the agents are given as a sequence `A : ℕ → Fin n`.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 4.2, proof of Claim 5, p. 11: 'Therefore, we have the following upper bound: sc^{h-1}(N) <= v_{r1}([1, d_{r2}]) + v_{r2}([d_{r2}+1, d_{r3}]) + ... + v_{rt}([d_{rt}+1, h-1]).'

import Definitions.hex_96.hex_97.Def_ChoresWMMS_Alg

namespace ChoresWMMS

open Finset

theorem chained_window_bound {n m : ℕ} (I : Instance (Fin n) (Fin m))
    (own : Fin m → Option (Fin n)) (hrun : IsAlgorithm1Run I own)
    (t : ℕ) (c : ℕ → ℕ) (A : ℕ → Fin n) (hc0 : c 0 = 0)
    (hmono : ∀ i < t, c i ≤ c (i + 1))
    (hact : ∀ i < t, ∀ e ∈ itemInterval (m := m) (c i + 1) (c (i + 1)), A i ∈ activeSet I own e) :
    socialCost I own (c t) univ ≤
      ∑ i ∈ range t, I.cost (A i) (itemInterval (c i + 1) (c (i + 1))) := by sorry

end ChoresWMMS
