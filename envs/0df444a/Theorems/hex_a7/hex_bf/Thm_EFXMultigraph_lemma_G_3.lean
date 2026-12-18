-- Prove2me | Theorems.hex_a7.hex_bf.Thm_EFXMultigraph_lemma_G_3
-- name    : EFXMultigraph.lemma_G_3
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-17T21:03:08.436959+00:00
-- url     : https://prove2.me/theorems/a7bf58f6-4fff-552a-9ac6-0f88e016609d
-- title:
--   Lemma G.3 — update F1 produces an allocation with FP1–FP5 for (k, u = j, v = i)
-- statement:
--   Lemma G.3 (arXiv:2606.18665v1, p. 60). If (F1) is executed on a height-one $X$ in which $k$ is non-resented and only $k$ may hold more than one unit bundle, and $a_{p,q}\succeq_pA_p(X)\cup X_p$ for every $p\to q$ with $p\ne k$ and $q$ a most-resented agent of $p$, then the result satisfies FP1–FP5 with respect to $(k,u=j,v=i)$.
--
--   Differences from the source:
--   - reading: Choose(i): the most valuable unallocated unit bundle for agent i (Def. 2.13) → IsChoose: a most valuable unallocated bundle among the unit bundles a_{i,j}, b_{j,i} (j ≠ i) that agent i may hold (Def. 2.4); ∅ if there is none (only possible for n = 1); reason: the proof of Lemma 2.14 (Cases 1-3, p. 10) and of Observation E.3 use exactly these bundles; a non-incident unit bundle (value v_i(∅)) would break the orientation
--   - reading: the procedure's tie-breaking is unspecified (argmax / argmin / which good is moved) → the procedure is a transition relation and the conclusion holds for every resolution of the ties; reason: the source's arguments do not depend on how ties are broken
--   - reading: agent holds (exactly / at most) one unit bundle → HoldsExactlyOneUnit: X_x = a_{x,j} or X_x = b_{j,x} for some j ≠ x; HoldsAtMostOneUnit: additionally X_x = ∅ allowed; reason: Definition 2.4 lists the unit bundles an agent may hold; an agent's bundle consists of whole unit bundles
--   - reading: agent k possesses (has / holds) a_{k,j} → Possesses: a_{k,j} ≠ ∅ and X_k ∩ E_{k,j} = a_{k,j}; reason: an empty unit bundle (e.g. a_{k,j} = ∅ for non-adjacent k, j) is not something an agent holds; otherwise 'k possesses a_{k,j}' would hold for every non-neighbour j
--   - reading: update F1 on agents i, j, k → F1Pre requires k ≠ j; reason: F1 assigns different bundles to k and j (Def. G.2); k ≠ i follows from k non-resented
-- source:
--   arXiv:2606.18665v1, Lemma G.3, p. 60 (PDF 60)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases

set_option autoImplicit false

open Classical

namespace EFXMultigraph

/-- Lemma G.3 (arXiv:2606.18665v1, p. 60). If update (F1) is executed on a height-one allocation `X`
in which `k` is non-resented and only `k` may hold more than one unit bundle, and for every resent
edge `p → q` with `p ≠ k` and `q` a most-resented agent of `p`, `a_{p,q} ⪰_p A_p(X) ∪ X_p`, then the
resulting allocation satisfies FP1–FP5 with respect to `(k, u = j, v = i)`. -/
theorem lemma_G_3 {n m : ℕ} (I : MultigraphInstance n m) (hI : I.Cancelable) (U : UnitBundles I)
    (X : Alloc n m) (hX : IsHeightOne U X) (i j k : Fin n)
    (hk : ¬ IsResented U X k) (hone : ∀ x, x ≠ k → HoldsAtMostOneUnit U X x)
    (hprop : ∀ p q, Resents U X p q → p ≠ k → MostResents U X p q →
      I.v p (Aset U X p ∪ X p) ≤ I.v p (U.a p q))
    (X' : Alloc n m) (hF1 : F1Result U X i j k X') :
    FP1to5 U X' k j i := by sorry

end EFXMultigraph
