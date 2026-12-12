-- Prove2me | Theorems.hex_d3.hex_40.Thm_RandAKR_lemma_15
-- name    : RandAKR.lemma_15
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T08:25:09.71352+00:00
-- url     : https://prove2.me/theorems/d3406efa-e38a-5516-ac84-b2b06a190be6
-- title:
--   Lemma 15 — blocks wider than $b$ use $o(q)$ columns
-- statement:
--   Throughout, $g$ is a nontrivial increasing property of bipartite graphs with $p$ rows and $q$ columns, $p\le q$, invariant under independent row and column permutations. Write $T=R_{1/3}(g)$, $g^*$ for the dual, $a=\lceil p/\sqrt q\rceil$ and $b=\lceil\sqrt q\rceil$. The two *signs* are $g$ and $g^*$.
--
--   **The chain.** While fewer than $q/2$ columns have been detached, let $U_w$ be the full $a\times w$ block together with the full rectangle on the remaining free lines, with both cross rectangles empty. Take the least $w\ge b$ for which either sign accepts $U_w$, and detach this block on a sign accepting it: there the block is full and its cross rectangles to later lines are empty, and on the opposite sign the values are complementary. Call the terminal rectangle $W$.
--
--   Fix $\varepsilon>0$. There is $\delta>0$ such that, whenever $T\le\delta\,p\sqrt q$, every chain with blocks of widths $w_1,\dots,w_m$ satisfies
--   $$\sum_{i:\,w_i>b}w_i\ \le\ \varepsilon q .$$
--
--   Hence all but a small fraction of the detached columns lie in standard $a\times b$ blocks.
--
--   **Formalization Note** The paper's hypothesis $T=o(p\sqrt q)$ becomes $T\le\delta\,p\sqrt q$, with $\delta$ depending only on the fixed constants. No separate size threshold is needed: the column bound $T\ge(q+1)/6$ together with $T\le\delta p\sqrt q$ already forces $p$ and $q$ to be large when $\delta$ is small. As in the paper, this is a step of a proof by contradiction: Theorem 2 implies that for small $\delta$ no such $g$ exists.
-- source:
--   X. Sun, C. Wang, An Omega(n^(3/2)) Randomized Query Lower Bound for Monotone Graph Properties, arXiv:2612.06110v2, https://arxiv.org/abs/2612.06110v2, p. 10, Lemma 15

import Mathlib
import Definitions.hex_3a.hex_05.Def_RandAKR_BlockChain

namespace RandAKR
theorem lemma_15 (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (p q : ℕ) (g : Set (Fin p × Fin q) → Bool), IsLowCostBip δ g →
      ∀ C : BlockSeq p q, C.IsChain g →
        (∑ i with blockWidth q < (C.cols i).card, ((C.cols i).card : ℝ)) ≤ ε * q := by sorry
end RandAKR
