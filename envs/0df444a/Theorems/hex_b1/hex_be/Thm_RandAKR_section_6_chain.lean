-- Prove2me | Theorems.hex_b1.hex_be.Thm_RandAKR_section_6_chain
-- name    : RandAKR.section_6_chain
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T08:24:40.358254+00:00
-- url     : https://prove2.me/theorems/b1bed8e8-72e6-5184-a056-7fe330d29ec0
-- title:
--   Section 6.2 — the chain of detached blocks exists and stays linear
-- statement:
--   Throughout, $g$ is a nontrivial increasing property of bipartite graphs with $p$ rows and $q$ columns, $p\le q$, invariant under independent row and column permutations. Write $T=R_{1/3}(g)$, $g^*$ for the dual, $a=\lceil p/\sqrt q\rceil$ and $b=\lceil\sqrt q\rceil$. The two *signs* are $g$ and $g^*$.
--
--   **The chain.** While fewer than $q/2$ columns have been detached, let $U_w$ be the full $a\times w$ block together with the full rectangle on the remaining free lines, with both cross rectangles empty. Take the least $w\ge b$ for which either sign accepts $U_w$, and detach this block on a sign accepting it: there the block is full and its cross rectangles to later lines are empty, and on the opposite sign the values are complementary. Call the terminal rectangle $W$.
--
--   There is $\delta>0$ such that, whenever $T\le\delta\,p\sqrt q$:
--
--   1. the procedure can be carried out, that is, a chain exists;
--   2. in every chain, the restriction after each number $i=0,1,\dots,m$ of detached blocks is symmetric on the remaining lines and nonconstant;
--   3. in every chain, the terminal rectangle $W$ has
--   $$\text{at least }\frac p3\text{ rows and at least }\frac q5\text{ columns.}$$
--
--   This supports every later use of the chain, in particular the choice of the fixed minterms inside the terminal completion.
--
--   **Formalization Note** The paper's hypothesis $T=o(p\sqrt q)$ becomes $T\le\delta\,p\sqrt q$, with $\delta$ depending only on the fixed constants. No separate size threshold is needed: the column bound $T\ge(q+1)/6$ together with $T\le\delta p\sqrt q$ already forces $p$ and $q$ to be large when $\delta$ is small. As in the paper, this is a step of a proof by contradiction: Theorem 2 implies that for small $\delta$ no such $g$ exists.
-- source:
--   X. Sun, C. Wang, An Omega(n^(3/2)) Randomized Query Lower Bound for Monotone Graph Properties, arXiv:2612.06110v2, https://arxiv.org/abs/2612.06110v2, p. 10, Section 6.2, the first two paragraphs

import Mathlib
import Definitions.hex_3a.hex_05.Def_RandAKR_BlockChain

namespace RandAKR
theorem section_6_chain :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (p q : ℕ) (g : Set (Fin p × Fin q) → Bool), IsLowCostBip δ g →
      (∃ C : BlockSeq p q, C.IsChain g) ∧
      ∀ C : BlockSeq p q, C.IsChain g →
        (∀ i ≤ C.m, IsSymmetric g (C.restriction i) (C.remRows i) (C.remCols i) ∧
          (C.restriction i).Nonconstant g) ∧
        (p : ℝ) / 3 ≤ (C.remRows C.m).card ∧ (q : ℝ) / 5 ≤ (C.remCols C.m).card := by sorry
end RandAKR
