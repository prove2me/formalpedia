-- Prove2me | Theorems.hex_9a.hex_31.Thm_RandAKR_theorem_2
-- name    : RandAKR.theorem_2
-- status  : Proved
-- author  : @Chengu Wang
-- created : 2026-12-12T08:25:46.126537+00:00
-- url     : https://prove2.me/theorems/9a317d0e-b0ed-528a-8225-bf90be682468
-- title:
--   Theorem 2 — $R_{1/3}(g)=\Omega(\max\{q,\,p\sqrt q\})$ for monotone bipartite graph properties
-- statement:
--   Let $g$ be a property of bipartite graphs with distinguished vertex classes of sizes $p\le q$: a $\{0,1\}$-valued function of subsets of the $p\times q$ cells that is invariant under independent permutations of the two classes. Assume that $g$ is monotone (increasing or decreasing in the edge set) and nontrivial. Let $R_{1/3}(g)$ be its bounded-error randomized query complexity, where one query reveals one cell.
--
--   There is an absolute constant $c>0$ such that for all $p\le q$ and all such $g$,
--   $$R_{1/3}(g)\ \ge\ c\,\max\{\,q,\ p\sqrt q\,\}.$$
--
--   The bound accommodates arbitrary class sizes: it is linear in the larger class for $p\le\sqrt q$, and equals $\Omega(p^{3/2})$ at $p=q$.
--
--   **Formalization Note** The paper assumes without loss of generality that monotone properties are increasing; the formal statement covers both directions. If $p=0$ or $q=0$ there is no nontrivial property.
-- source:
--   X. Sun, C. Wang, An Omega(n^(3/2)) Randomized Query Lower Bound for Monotone Graph Properties, arXiv:2612.06110v2, https://arxiv.org/abs/2612.06110v2, p. 2, Theorem 2

import Mathlib
import Definitions.hex_ea.hex_55.Def_RandAKR_Bipartite

namespace RandAKR
theorem theorem_2 :
    ∃ c : ℝ, 0 < c ∧ ∀ (p q : ℕ), p ≤ q → ∀ g : Set (Fin p × Fin q) → Bool,
      IsBipartiteProperty g → (Monotone g ∨ Antitone g) → IsNontrivial g →
        c * max (q : ℝ) (p * Real.sqrt q) ≤ R g := by sorry
end RandAKR
