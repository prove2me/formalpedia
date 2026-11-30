-- Prove2me | Theorems.hex_93.hex_0b.Thm_SignFreeOracle_Separation_Tree_hitting_general
-- name    : SignFreeOracle.Separation.Tree.hitting_general
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:17:23.969668+00:00
-- url     : https://prove2.me/theorems/930bbcaa-4a8f-417a-890b-82b9d462bc3a
-- title:
--   Self-similar tree hitting bound with budget $4n\cdot 2^{\sqrt n}$
-- statement:
--   **Hardness of reaching a marked leaf of the self-similar tree, with a polynomially enlarged query budget.**
--
--   Let $n$ be admissible and large, $K=\sqrt n$, and let $\widehat T=\widehat T_{n,K}$ be the self-similar tree (Definition 3.6): a perfect tree of branching $d_{n,K}-1=n-1$ and depth $\ell_{n,K}=10\,n^2\log n$, with $\sqrt n$ fresh copies of $\widehat T_{n,j}$ ($1\le j<K$) attached to every internal vertex. Its marked vertices are the leaves of the outer perfect tree (the $0$-level leaves). The vertices are labelled by a uniformly random permutation $\pi$, and a query $(x,i)$ returns the $i$-th entry (in increasing label order) of the neighbour list of the vertex labelled $x$, or $x$ itself if $i$ is out of range.
--
--   Let $A$ be a randomized query algorithm that starts from the label of the root, is *root-local* (every queried label is the root label or an earlier answer) and makes at most $q$ queries, where
--   $$ q < 4n\cdot 2^{\sqrt n}. $$
--   Then the probability, over $\pi$ and the coins of $A$, that the root or some queried address or answer is a marked leaf satisfies
--   $$ \Pr[\text{a marked leaf is reached}] \le 2^{-2n\log_2 n}. $$
--
--   This is Lemma 4.3 with the budget enlarged by the factor $4n$; the enlargement is needed when the tree is simulated inside a larger graph, where answering a query at the tree root may cost two tree queries.
--
--   **Formalization Note** The statement is the formal statement of `SignFreeOracle.Separation.lemma_4_3` with the budget hypothesis `q < 2 ^ Nat.sqrt n` replaced by `q < 4 * n * 2 ^ Nat.sqrt n`.
-- source:
--   Hamoudi, Le Borgne, Teganahally Sridhara, Quantum Advantage with Sign-Free Proofs, Lemma 4.3 (p.14); proof via HBS26 App. C, Lemma 3.13/Prop. C.6, with budget enlarged

import Definitions.hex_f2.hex_29.Def_SignFreeOracle_Separation_Family
import Definitions.hex_ff.hex_5c.Def_SignFreeOracle_Separation_Experiments

set_option autoImplicit false

namespace SignFreeOracle.Separation.Tree

open SignFreeOracle.Separation QAlgorithms.Complexity

theorem hitting_general : ∃ n₀ : ℕ, ∀ n, n₀ ≤ n → Admissible n →
    let T := selfSimilar n (Nat.sqrt n)
    ∀ (root : Fin T.size), root.val = 0 →
    ∀ (q : ℕ) (A : RandomQuery (Fin T.size × ℕ) (Fin T.size) (Fin T.size)),
      q < 4 * n * 2 ^ Nat.sqrt n → A.budget q → RootLocal (treeGraph T) A root →
      permMean (fun π => traceProbability A (anyGraphQuery (treeGraph T) π) (π root)
        (fun history => (π.symm (π root)).val ∈ T.marked ∨
          ∃ e ∈ history, (π.symm e.1.1).val ∈ T.marked ∨ (π.symm e.2).val ∈ T.marked)) ≤
        (2 : ℝ) ^ (-2 * (n : ℝ) * logN n) := by sorry

end SignFreeOracle.Separation.Tree
