-- Prove2me | Theorems.hex_a3.hex_80.Thm_EFXMultigraph_lemma_4_6
-- name    : EFXMultigraph.lemma_4_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:58:56.317879+00:00
-- url     : https://prove2.me/theorems/a380bf36-d87e-5a28-9eba-f913c6f83d9b
-- title:
--   Lemma 4.6 — Reduce Trees(X, h0) makes the allocation height-one while protecting H and h0
-- statement:
--   Lemma 4.6 (arXiv:2606.18665v1, p. 14). Let $X$ be a basic partial allocation, $H,G,\{h_0\}$ a partition of the agents and $p\in H$ such that (1) for every $j\notin H$ and $i=\arg\max_{\ell\in H\setminus p}v_j(a_{j,\ell})$, $a_{i,j}$ is not allocated to $i$; (2) $X_p=a_{p,h_0}$ and $p$ resents nobody; (3) $h_0$ is not resented and every resent path not including $h_0$ has length (at most) 1; (4) every agent of $N\setminus H$ holds only one unit bundle. After Reduce Trees$(X,h_0)$: the allocation is height-one; the agents of $H$ keep their bundles and non-resented $h\in H\setminus p$ stay non-resented; for $h\in H$ and $t\notin\{h,h_0\}$ no allocated unit bundle of $E_{h,t}$ becomes unallocated; $h_0$ remains non-resented.
--
--   Differences from the source:
--   - reading: Choose(i): the most valuable unallocated unit bundle for agent i (Def. 2.13) → IsChoose: a most valuable unallocated bundle among the unit bundles a_{i,j}, b_{j,i} (j ≠ i) that agent i may hold (Def. 2.4); ∅ if there is none (only possible for n = 1); reason: the proof of Lemma 2.14 (Cases 1-3, p. 10) and of Observation E.3 use exactly these bundles; a non-incident unit bundle (value v_i(∅)) would break the orientation
--   - reading: the procedure's tie-breaking is unspecified (argmax / argmin / which good is moved) → the procedure is a transition relation and the conclusion holds for every resolution of the ties; reason: the source's arguments do not depend on how ties are broken
--   - reading: agent holds (exactly / at most) one unit bundle → HoldsExactlyOneUnit: X_x = a_{x,j} or X_x = b_{j,x} for some j ≠ x; HoldsAtMostOneUnit: additionally X_x = ∅ allowed; reason: Definition 2.4 lists the unit bundles an agent may hold; an agent's bundle consists of whole unit bundles
--   - reading: for i = argmax_{ℓ∈H\p} v_j(a_{j,ℓ}), a_{i,j} is not allocated to i → for some maximizer i over H \ {p} (if nonempty), X_i ∩ a_{i,j} = ∅; reason: the argmax is not unique in general and the proof of Lemma 4.3 (invariant 2) uses one maximizer
-- source:
--   arXiv:2606.18665v1, Lemma 4.6, p. 14 (PDF 14)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph

set_option autoImplicit false

open Classical

namespace EFXMultigraph

/-- Lemma 4.6 (arXiv:2606.18665v1, p. 14). Let `X` be a basic partial allocation, `H, G, {h0}` a
partition of the agents and `p ∈ H` such that:
1. for every `j ∉ H` and `i = argmax_{ℓ ∈ H \ p} v_j(a_{j,ℓ})`, `a_{i,j}` is not allocated to `i`;
2. `X_p = a_{p,h0}` and `p` resents nobody;
3. `h0` is not resented, and every path of the resent graph not including `h0` has length (at
   most) 1;
4. every agent of `N \ H` holds only one unit bundle.
Then after `Reduce Trees(X, h0)` the allocation is height-one; the agents of `H` hold their initial
bundles, and every non-resented `h ∈ H \ p` stays non-resented; for every `h ∈ H` and `t ∉ {h, h0}`
no allocated unit bundle in `E_{h,t}` becomes unallocated; `h0` remains non-resented. -/
theorem lemma_4_6 {n m : ℕ} (I : MultigraphInstance n m) (hI : I.Cancelable) (U : UnitBundles I)
    (X : Alloc n m) (hX : IsBasic U X) (H : Finset (Fin n)) (h0 : Fin n) (hh0 : h0 ∉ H)
    (p : Fin n) (hp : p ∈ H)
    (h1 : ∀ j, j ∉ H → (H.erase p).Nonempty → ∃ i ∈ H.erase p,
      (∀ l ∈ H.erase p, I.v j (U.a j l) ≤ I.v j (U.a j i)) ∧ Disjoint (X i) (U.a i j))
    (h2 : X p = U.a p h0 ∧ ∀ y, ¬ Resents U X p y)
    (h3 : ¬ IsResented U X h0 ∧
      ∀ x y z, Resents U X x y → Resents U X y z → x = h0 ∨ y = h0 ∨ z = h0)
    (h4 : ∀ x, x ∉ H → HoldsExactlyOneUnit U X x)
    (X' : Alloc n m) (len : ℕ) (hrun : ReduceTreesRun U X h0 X' len) :
    IsHeightOne U X' ∧
    (∀ h ∈ H, X' h = X h) ∧ (∀ h ∈ H, h ≠ p → ¬ IsResented U X h → ¬ IsResented U X' h) ∧
    (∀ h ∈ H, ∀ t, t ≠ h → t ≠ h0 → ∀ B : Finset (Fin m),
      (B = U.a h t ∨ B = U.b h t ∨ B = U.a t h ∨ B = U.b t h) →
        ¬ Disjoint B (allocated X) → ¬ Disjoint B (allocated X')) ∧
    ¬ IsResented U X' h0 := by sorry

end EFXMultigraph
