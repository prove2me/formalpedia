-- Prove2me | Theorems.hex_86.hex_a6.Thm_EFXMultigraph_choose_poly
-- name    : EFXMultigraph.choose_poly
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T06:38:10.652605+00:00
-- url     : https://prove2.me/theorems/86a60679-1d67-5732-ab63-4bbb48bad238
-- title:
--   $\mathrm{Choose}(i)$ is computable with polynomially many value queries
-- statement:
--   Let $X$ be an allocation of a multigraph instance with unit bundles $a_{i,j}, b_{i,j}$ (Definition 2.2), and let $i$ be an agent. Recall (Definition 2.13) that $\mathrm{Choose}(i)$ returns a most valuable, for agent $i$, unallocated unit bundle among those agent $i$ may hold, namely the bundles $a_{i,j}$ and $b_{j,i}$ with $j \neq i$; if no such bundle is unallocated it returns $\emptyset$.
--
--   There is a single value-oracle algorithm which, given the multigraph, the tables of unit bundles, the allocation $X$ and the agent $i$, returns a value of $\mathrm{Choose}(i)$ in $X$ and makes at most $p(n+m)$ value queries, for a fixed polynomial $p$:
--   $$\mathrm{Choose}(i) \text{ is computable with } p(n+m) \text{ queries } v_i(S).$$
--
--   This is the elementary step used by Greedy Orientation (Algorithm 1), BreakTree (Algorithm 2) and the update rules U2 and Update D; the polynomial-time claim of Theorem 3.4 needs it in the value-oracle cost model of the mission.
--
--   **Formalization Note** The algorithm is an `OracleProg`; ties are resolved arbitrarily, and the statement asserts that the output satisfies the tie-free specification `IsChoose`.
-- source:
--   Afshinmehr, Ashuri, Mahmoudkhan, Mehlhorn, Shahrezaei, EFX Allocations Exist on Multi-Graphs, arXiv:2606.18665v1, https://arxiv.org/abs/2606.18665, Definition 2.13 (p. 9); polynomial-time claim of Theorem 3.4 (p. 11)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph

set_option autoImplicit false

open Classical

namespace EFXMultigraph

theorem choose_poly :
    ∃ (C : ∀ n m : ℕ, Multigraph n m → (Fin n → Fin n → Finset (Fin m)) →
        (Fin n → Fin n → Finset (Fin m)) → Alloc n m → Fin n → OracleProg n m (Finset (Fin m)))
      (p : Polynomial ℕ),
      ∀ (n m : ℕ) (I : MultigraphInstance n m) (U : UnitBundles I) (X : Alloc n m) (i : Fin n),
        IsChoose U X i ((C n m I.graph U.a U.b X i).eval I.v) ∧
          (C n m I.graph U.a U.b X i).queries I.v ≤ p.eval (n + m) := by sorry

end EFXMultigraph
