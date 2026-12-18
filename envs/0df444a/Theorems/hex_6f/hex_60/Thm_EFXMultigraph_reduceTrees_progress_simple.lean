-- Prove2me | Theorems.hex_6f.hex_60.Thm_EFXMultigraph_reduceTrees_progress_simple
-- name    : EFXMultigraph.reduceTrees_progress_simple
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T06:38:10.917169+00:00
-- url     : https://prove2.me/theorems/6f609d4c-7f70-5b38-bd8e-3daef4f363f3
-- title:
--   Reduce Trees cannot get stuck on a simple allocation
-- statement:
--   Let $X$ be a simple allocation (Definition 2.10) and $r$ a non-resented agent. Then $\mathrm{Reduce\ Trees}(X, r)$ (Algorithm 3) cannot get stuck: for every partial execution of it, if the current resent tree still has height more than one, then a critical path of that tree (Definition 4.1) exists and $\mathrm{BreakTree}$ (Algorithm 2) can be executed on it.
--
--   This is the well-definedness of Algorithm 3 implicit in Lemma 4.4, as used by Algorithm 4 (Remove Trees).
--
--   **Formalization Note** The conclusion is the existence of a `BreakTreeStep` from the current state of any `ReduceTreesPrefix`.
-- source:
--   Afshinmehr, Ashuri, Mahmoudkhan, Mehlhorn, Shahrezaei, EFX Allocations Exist on Multi-Graphs, arXiv:2606.18665v1, https://arxiv.org/abs/2606.18665, Lemma 4.4 (p. 14) and its proof in Appendix B (p. 37); Algorithms 2–3, Definition 4.1 (pp. 12–13)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph

set_option autoImplicit false

open Classical

namespace EFXMultigraph

theorem reduceTrees_progress_simple {n m : ℕ} (I : MultigraphInstance n m) (hI : I.Cancelable)
    (U : UnitBundles I) (X : Alloc n m) (hX : IsSimple U X) (r : Fin n) (hr : ¬ IsResented U X r)
    (len : ℕ) (Xs : ℕ → Alloc n m) (roots : ℕ → Fin n)
    (hpre : ReduceTreesPrefix U X r len Xs roots)
    (hH : TreeHeightGtOne U (Xs len) (roots len)) :
    ∃ X' j, BreakTreeStep U (Xs len) (roots len) X' j := by sorry

end EFXMultigraph
