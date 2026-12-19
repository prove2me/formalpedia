-- Prove2me | Theorems.hex_68.hex_07.Thm_ChoresWMMS_lemma_2_gi_partition
-- name    : ChoresWMMS.lemma_2_gi_partition
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T12:46:56.124481+00:00
-- url     : https://prove2.me/theorems/6807483c-6371-58ff-8a25-ab13e75270d7
-- title:
--   Lemma 2, $G_i$ partition ($i\ge2$): item costs for $G_i$ and $w_j = 2^d\cdot 2w_i$ for $j<i$
-- statement:
--   This records the item costs behind the WMMS-defining partition for the agents of $G_i$, $i\ge2$, in the proof of Lemma 2 (Section 5.1), for the lower-bound instance $I$ of Theorem 4.
--
--   Recall the instance: $\Delta = 2^k$ with $k\ge 2$, the group $G_j$ has $n_j=\Delta^{j-1}$ agents, $w_1 = 1$ and $w_j = 2^{j-2}/n_j$ for $j\ge 2$; for $j\ge2$ the block $M_j$ splits as $M_j^1\cup M_j^2$, $T_j\subseteq M_j^1$ has $|T_j| = m_j/3-(m_1+\dots+m_{j-1})$, $T_j' = M_j^1\setminus T_j$ and $B_j = M_1\cup\dots\cup M_{j-1}\cup T_j$. Fix $2\le i\le k$ and an agent $a\in G_i$ with cost function $v_i$ and weight $w_i$. Then:
--
--   1. for $j>i$, every item $e\in M_j^1$ has $v_i(e) = w_j$;
--   2. for $j>i$, any two items $e,e'\in M_j^2$ have $v_i(e)+v_i(e') = w_j$;
--   3. every item $e\in M_i^2$ has $v_i(e) = w_i$;
--   4. every item $e\in T_i'$ has $v_i(e) = 0$;
--   5. every item $e\in B_i$ has $v_i(e) = 2w_i$;
--   6. for every $1\le j<i$ the item value $2w_i$ divides $w_j$ by a power of two:
--   $$w_j = 2^{d}\cdot 2w_i\qquad\text{for some } d\in\mathbb N .$$
--
--   These are the facts the proof of Lemma 2 uses for agents of $G_i$. The items of $B_i$ can be split among $G_1\cup\dots\cup G_{i-1}$ so that each agent of $G_j$ receives exactly $w_j/(2w_i)$ of them, a cost equal to her weight (item 6). Each agent of $G_i$ receives one item of $M_i^2$, and the items of $T_i'$ add nothing (items 3–4). Each agent of $G_j$, $j>i$, receives one item of $M_j^1$ or two items of $M_j^2$ (items 1–2). Every bundle then costs exactly its owner's weight, which gives $\mathrm{WMMS}_i = w_i$.
--
--   **Formalization Note** The instance is `thm4Instance k` from `Def_ChoresWMMS_LowerBound`. The items `Sum.inr ⟨g, Sum.inl p⟩` and `Sum.inr ⟨g, Sum.inr q⟩` are the items of $M_{g+2}^1$ and $M_{g+2}^2$; $T_i$ consists of the first `tSize k i` items of $M_i^1$, and `inB i` is the indicator of $B_i$. The weights are the printed, unnormalized ones.
-- source:
--   arXiv:2510.06581v2 (Constant Weighted Maximin Share Approximations for Chores), Section 5.1, p. 17, proof of Lemma 2: 'all the items in B_i can be allocated to agents in G_1 u ... u G_{i-1} such that every agent gets a bundle of items whose value equals her weight. This is possible since the value of any item in B_i is 2w_i, which divides each w_j with j < i', followed by the four-bullet WMMS partition for agents in G_i; item costs from the definition of v_i on p. 16

import Definitions.hex_2b.hex_5c.Def_ChoresWMMS_LowerBound

namespace ChoresWMMS

open Finset

theorem lemma_2_gi_partition (k i : ℕ) (hk : 2 ≤ k) (hi : 2 ≤ i) (a : T4Agent k) (ha : T4.agentGroup a = i) :
    (∀ (g : Fin (k - 1)) (p : Fin ((2 ^ k) ^ (g.val + 1) / 2)), i < g.val + 2 →
        (thm4Instance k).v a (Sum.inr ⟨g, Sum.inl p⟩) = T4.weight k (g.val + 2)) ∧
    (∀ (g : Fin (k - 1)) (q q' : Fin ((2 ^ k) ^ (g.val + 1))), i < g.val + 2 →
        (thm4Instance k).v a (Sum.inr ⟨g, Sum.inr q⟩) +
          (thm4Instance k).v a (Sum.inr ⟨g, Sum.inr q'⟩) = T4.weight k (g.val + 2)) ∧
    (∀ (g : Fin (k - 1)) (q : Fin ((2 ^ k) ^ (g.val + 1))), g.val + 2 = i →
        (thm4Instance k).v a (Sum.inr ⟨g, Sum.inr q⟩) = (thm4Instance k).w a) ∧
    (∀ (g : Fin (k - 1)) (p : Fin ((2 ^ k) ^ (g.val + 1) / 2)), g.val + 2 = i →
        T4.tSize k i ≤ p.val → (thm4Instance k).v a (Sum.inr ⟨g, Sum.inl p⟩) = 0) ∧
    (∀ e : T4Item k, T4.inB i e = true → (thm4Instance k).v a e = 2 * (thm4Instance k).w a) ∧
    (∀ j : ℕ, 1 ≤ j → j < i → ∃ d : ℕ, T4.weight k j = 2 ^ d * (2 * (thm4Instance k).w a)) := by sorry

end ChoresWMMS
