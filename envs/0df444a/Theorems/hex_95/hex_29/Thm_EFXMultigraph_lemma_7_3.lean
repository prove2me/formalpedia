-- Prove2me | Theorems.hex_95.hex_29.Thm_EFXMultigraph_lemma_7_3
-- name    : EFXMultigraph.lemma_7_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:00:34.119524+00:00
-- url     : https://prove2.me/theorems/952994e8-a708-5589-8b5d-7211327d34b8
-- title:
--   Lemma 7.3 — U2 is well defined and keeps height one, the support pair and single unit bundles
-- statement:
--   Lemma 7.3 (arXiv:2606.18665v1, p. 18). Update rule (U2) is well-defined, and after executing (U2): (1) the allocation is height-one; (2) $(s,t)$ remains a support pair; (3) every agent except $t$ holds exactly one unit bundle; (4) no new resent is created from $t$ and $s$ to other agents; (5) $q$ weak most-resents $p$.
--
--   Differences from the source:
--   - reading: Choose(i): the most valuable unallocated unit bundle for agent i (Def. 2.13) → IsChoose: a most valuable unallocated bundle among the unit bundles a_{i,j}, b_{j,i} (j ≠ i) that agent i may hold (Def. 2.4); ∅ if there is none (only possible for n = 1); reason: the proof of Lemma 2.14 (Cases 1-3, p. 10) and of Observation E.3 use exactly these bundles; a non-incident unit bundle (value v_i(∅)) would break the orientation
--   - reading: the procedure's tie-breaking is unspecified (argmax / argmin / which good is moved) → the procedure is a transition relation and the conclusion holds for every resolution of the ties; reason: the source's arguments do not depend on how ties are broken
--   - reading: agent holds (exactly / at most) one unit bundle → HoldsExactlyOneUnit: X_x = a_{x,j} or X_x = b_{j,x} for some j ≠ x; HoldsAtMostOneUnit: additionally X_x = ∅ allowed; reason: Definition 2.4 lists the unit bundles an agent may hold; an agent's bundle consists of whole unit bundles
--   - reading: U2 is well-defined → the bundles assigned before Reduce Trees (u2Assign with X'_q = Choose(q)) are pairwise disjoint; reason: the proof of well-definedness (p. 18) shows exactly that the new bundles can be allocated simultaneously
--   - encoding: every j ∉ {p, t} with X_j ⊆ E_{j,t} gets a_{j,t}; X'_q = Choose(q) → the rule is applied to j ∉ {p, t, q}; q's bundle is Choose(q), computed after the other assignments; reason: q's bundle is set by Choose in the same update; only the degenerate case a_{q,p} = ∅ could make q satisfy X_q ⊆ E_{q,t}
-- source:
--   arXiv:2606.18665v1, Lemma 7.3, p. 18 (PDF 18)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping

set_option autoImplicit false

open Classical

namespace EFXMultigraph

/-- Lemma 7.3 (arXiv:2606.18665v1, p. 18). Update rule (U2) is well-defined (the reassigned bundles
are pairwise disjoint), and after executing (U2) (including `Reduce Trees(X', q)`):
1. the allocation is height-one; 2. `(s, t)` remains a support pair; 3. every agent except `t`
has exactly one unit bundle; 4. no new resent is created from agents `t` and `s` to other agents;
5. agent `q` weak most-resents agent `p`. -/
theorem lemma_7_3 {n m : ℕ} (I : MultigraphInstance n m) (hI : I.Cancelable) (U : UnitBundles I)
    (X : Alloc n m) (s t p q : Fin n) (hpre : U2Pre U X s t p q)
    (B : Finset (Fin m)) (hB : IsChoose U (u2Assign U X t p q) q B) :
    IsAllocation (Function.update (u2Assign U X t p q) q B) ∧
    ∀ X'' len, ReduceTreesRun U (Function.update (u2Assign U X t p q) q B) q X'' len →
      IsHeightOne U X'' ∧ IsSupportPair U X'' s t ∧ (∀ x, x ≠ t → HoldsExactlyOneUnit U X'' x) ∧
      (∀ x y, (x = t ∨ x = s) → Resents U X'' x y → Resents U X x y) ∧
      WeakMostResents U X'' q p := by sorry

end EFXMultigraph
