-- Prove2me | Theorems.hex_74.hex_a5.Thm_ChoresWMMS_y_increment
-- name    : ChoresWMMS.y_increment
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T19:50:09.911129+00:00
-- url     : https://prove2.me/theorems/74a5ccfd-4b24-5cd7-b4c9-af3ce7946f17
-- title:
--   $Y_i=3\sum W-sc^{d}(S)$ is the cost increment after round $d$, and $Y_i\ge0$
-- statement:
--   This justifies the definition of the quantities $Y_i$ before the refined bound (1) in the proof of Claim 5 (Section 4.2, pp. 11–12):
--
--   $$
--   Y_i=3(W_{r_i}+\dots+W_{r_{i+1}-1})-sc^{d_{r_{i+1}}}(G_{r_i}\cup\dots\cup G_{r_{i+1}-1})
--   $$
--
--   "denote[s] the increment of the total cost of agents in $G_{r_i}\cup\dots\cup G_{r_{i+1}-1}$ from the end of round $d_{r_{i+1}}$ to the round when all of them become inactive (when their total cost becomes $3(W_{r_i}+\dots+W_{r_{i+1}-1})$ by Claim 2)."
--
--   Let $I$ be a canonical instance with $m$ items, and consider any run of Algorithm 1. Let $S$ be a set of agents, each of whom eventually reaches cost at least $3w_a$, that is, becomes inactive. Write $sc^{h}(S)$ for the total cost of the bundles of the agents of $S$ after round $h$. Then, for every round $d$:
--
--   1. $sc^{m}(S)=3\sum_{a\in S}w_a$;
--   2. $3\sum_{a\in S}w_a-sc^{d}(S)=sc^{m}(S)-sc^{d}(S)$, so this quantity is the increment of the total cost of $S$ after round $d$;
--   3. $3\sum_{a\in S}w_a-sc^{d}(S)\ge0$.
--
--   With $S=G_{r_i}\cup\dots\cup G_{r_{i+1}-1}$ and $d=d_{r_{i+1}}$, the quantity in item 2 is $Y_i$, so $Y_i$ is the increment described in the paper and is nonnegative.
--
--   **Formalization Note** $sc^h(S)$ is `socialCost I own h S`. "Becomes inactive" is `∃ h ≤ m, 3 * I.w a ≤ I.cost a (bundleAfter own h a)`, the hypothesis of the platform theorem `exit_cost_exact`.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 4.2, proof of Claim 5, pp. 11-12: 'let Y_i = 3(W_{ri} + ... + W_{r_{i+1}-1}) - sc^{d_{r_{i+1}}}(G_{ri} ∪ ... ∪ G_{r_{i+1}-1}) denote the increment of the total cost ... (when their total cost becomes 3(W_{ri} + ... + W_{r_{i+1}-1}) by Claim 2).'

import Definitions.hex_96.hex_97.Def_ChoresWMMS_Alg

namespace ChoresWMMS

open Finset

theorem y_increment {n m : ℕ} [NeZero n] (I : Instance (Fin n) (Fin m))
    (hI : IsCanonical I) (own : Fin m → Option (Fin n)) (hrun : IsAlgorithm1Run I own)
    (S : Finset (Fin n))
    (hS : ∀ a ∈ S, ∃ h ≤ m, 3 * I.w a ≤ I.cost a (bundleAfter own h a)) (d : ℕ) :
    socialCost I own m S = 3 * ∑ a ∈ S, I.w a ∧
    3 * ∑ a ∈ S, I.w a - socialCost I own d S = socialCost I own m S - socialCost I own d S ∧
    0 ≤ 3 * ∑ a ∈ S, I.w a - socialCost I own d S := by sorry

end ChoresWMMS
