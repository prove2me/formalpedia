-- Prove2me | Theorems.hex_bc.hex_d7.Thm_EFXMultigraph_reduceTrees_progress_43
-- name    : EFXMultigraph.reduceTrees_progress_43
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T06:38:15.967394+00:00
-- url     : https://prove2.me/theorems/bcd7d449-b37c-5cff-a188-7955ec85f042
-- title:
--   Reduce Trees cannot get stuck under the hypotheses of Lemma 4.3
-- statement:
--   Let $X$ be a basic partial allocation (Definition 2.10), and let $H$, $G$, $\{h_0\}$ be a partition of the agents together with an agent $p \in H$, satisfying the four hypotheses of Lemma 4.3:
--
--   1. for every agent $r \notin H$ and $i = \arg\max_{\ell \in H \setminus p} v_r(a_{r,\ell})$, the unit bundle $a_{i,r}$ is not allocated to agent $i$;
--   2. agent $p$'s bundle is a unit bundle in $E_{p,h_0}$, and $p$ resents nobody;
--   3. $h_0$ is non-resented;
--   4. every agent in $N \setminus H$ holds exactly one unit bundle.
--
--   Then $\mathrm{Reduce\ Trees}(X, h_0)$ cannot get stuck: for every partial execution of it, if the current resent tree still has height more than one, then a critical path of that tree exists and $\mathrm{BreakTree}$ can be executed on it.
--
--   This is the well-definedness of Algorithm 3 implicit in Lemma 4.3: the proof of Lemma 4.3 shows that the current root stays non-resented and the resent graph stays a forest along the execution, so the critical path of Definition 4.1 exists.
--
--   **Formalization Note** The conclusion is the existence of a `BreakTreeStep` from the current state of any `ReduceTreesPrefix`.
-- source:
--   Afshinmehr, Ashuri, Mahmoudkhan, Mehlhorn, Shahrezaei, EFX Allocations Exist on Multi-Graphs, arXiv:2606.18665v1, https://arxiv.org/abs/2606.18665, Lemma 4.3 (pp. 13–14) and its proof in Appendix B (pp. 35–37); Algorithms 2–3, Definition 4.1 (pp. 12–13)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph

set_option autoImplicit false

open Classical

namespace EFXMultigraph

theorem reduceTrees_progress_43 {n m : ℕ} (I : MultigraphInstance n m) (hI : I.Cancelable)
    (U : UnitBundles I)
    (X : Alloc n m) (hX : IsBasic U X) (H : Finset (Fin n)) (h0 : Fin n) (hh0 : h0 ∉ H)
    (p : Fin n) (hp : p ∈ H)
    (h1 : ∀ r, r ∉ H → (H.erase p).Nonempty → ∃ i ∈ H.erase p,
      (∀ l ∈ H.erase p, I.v r (U.a r l) ≤ I.v r (U.a r i)) ∧ Disjoint (X i) (U.a i r))
    (h2 : (X p = U.a p h0 ∨ X p = U.b h0 p) ∧ ∀ y, ¬ Resents U X p y)
    (h3 : ¬ IsResented U X h0)
    (h4 : ∀ x, x ∉ H → HoldsExactlyOneUnit U X x)
    (len : ℕ) (Xs : ℕ → Alloc n m) (roots : ℕ → Fin n)
    (hpre : ReduceTreesPrefix U X h0 len Xs roots)
    (hH : TreeHeightGtOne U (Xs len) (roots len)) :
    ∃ X' j, BreakTreeStep U (Xs len) (roots len) X' j := by sorry

end EFXMultigraph
