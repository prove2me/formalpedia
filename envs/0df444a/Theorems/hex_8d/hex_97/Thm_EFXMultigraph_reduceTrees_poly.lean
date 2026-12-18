-- Prove2me | Theorems.hex_8d.hex_97.Thm_EFXMultigraph_reduceTrees_poly
-- name    : EFXMultigraph.reduceTrees_poly
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T06:38:20.190136+00:00
-- url     : https://prove2.me/theorems/8d97e4eb-8e79-5ca7-952e-9726d9a81d47
-- title:
--   Reduce Trees runs with polynomially many value queries when it cannot get stuck
-- statement:
--   Let $X$ be an allocation and $h_0$ an agent. Consider executions of Algorithm 3, $\mathrm{Reduce\ Trees}(X, h_0)$: as long as the current resent tree (rooted at the current root, initially $h_0$) has height more than one, it executes $\mathrm{BreakTree}$ (Algorithm 2) along a critical path (Definition 4.1) and continues with the tree rooted at the end vertex of that path.
--
--   Assume that
--
--   1. every partial execution of $\mathrm{Reduce\ Trees}(X, h_0)$ has at most $n$ iterations of the while loop, and
--   2. in every partial execution whose current tree still has height more than one, a $\mathrm{BreakTree}$ step can be executed (a critical path exists).
--
--   Then a single value-oracle algorithm, receiving the multigraph, the unit-bundle tables, $X$ and $h_0$, returns the output of a complete execution of $\mathrm{Reduce\ Trees}(X, h_0)$, using at most $p(n+m)$ value queries for a fixed polynomial $p$.
--
--   The hypotheses are provided by Lemma 4.3 and Lemma 4.4 (bound on the number of iterations) together with the corresponding progress statements; this is the algorithmic content of Reduce Trees needed in Algorithm 4 and in the update rules (U2, the case analyses of Appendices E and H).
--
--   **Formalization Note** Executions are the relational ones of the mission (`ReduceTreesPrefix`, `ReduceTreesRun`), where ties in critical paths and in Choose are not broken.
-- source:
--   Afshinmehr, Ashuri, Mahmoudkhan, Mehlhorn, Shahrezaei, EFX Allocations Exist on Multi-Graphs, arXiv:2606.18665v1, https://arxiv.org/abs/2606.18665, Algorithms 2 and 3 (pp. 12–13), Lemma 4.3 (pp. 13–14); polynomial-time claim of Theorem 3.4 (p. 11)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph

set_option autoImplicit false

open Classical

namespace EFXMultigraph

theorem reduceTrees_poly :
    ∃ (RT : ∀ n m : ℕ, Multigraph n m → (Fin n → Fin n → Finset (Fin m)) →
        (Fin n → Fin n → Finset (Fin m)) → Alloc n m → Fin n → OracleProg n m (Alloc n m))
      (p : Polynomial ℕ),
      ∀ (n m : ℕ) (I : MultigraphInstance n m) (U : UnitBundles I) (X : Alloc n m) (h0 : Fin n),
        (∀ len Xs roots, ReduceTreesPrefix U X h0 len Xs roots → len ≤ n) →
        (∀ len Xs roots, ReduceTreesPrefix U X h0 len Xs roots →
          TreeHeightGtOne U (Xs len) (roots len) →
            ∃ X' j, BreakTreeStep U (Xs len) (roots len) X' j) →
        (∃ len, ReduceTreesRun U X h0 ((RT n m I.graph U.a U.b X h0).eval I.v) len) ∧
          (RT n m I.graph U.a U.b X h0).queries I.v ≤ p.eval (n + m) := by sorry

end EFXMultigraph
