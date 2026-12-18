-- Prove2me | Theorems.hex_99.hex_70.Thm_EFXMultigraph_lemma_4_6g
-- name    : EFXMultigraph.lemma_4_6g
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T06:55:43.108648+00:00
-- url     : https://prove2.me/theorems/9970c8ab-c95b-5aca-adef-fe5e69d5b237
-- title:
--   Lemma 4.6 (generalized first hypothesis): Reduce Trees yields height-one
-- statement:
--   This is Lemma 4.6 of the paper with its first hypothesis slightly weakened.
--
--   Let $X$ be a basic partial allocation, let $H$, $G$, $\{h_0\}$ partition the agents and let $p\in H$. Assume
--
--   1. for every agent $j\notin H$, if $H\setminus\{p\}\neq\emptyset$, some maximizer $i\in\arg\max_{\ell\in H\setminus\{p\}} v_j(a_{j,\ell})$ satisfies $X_i\cap a_{i,j}=\emptyset$ **or** $X_i\cap a_{j,i}=\emptyset$;
--   2. $X_p=a_{p,h_0}$ and $p$ resents nobody;
--   3. $h_0$ is non-resented and every resent path of length two contains $h_0$;
--   4. every agent outside $H$ holds exactly one unit bundle.
--
--   Then every complete execution of $\mathrm{Reduce\ Trees}(X,h_0)$ returns a height-one allocation $X'$ in which the agents of $H$ hold their initial bundles, every non-resented $h\in H\setminus\{p\}$ stays non-resented, for every $h\in H$ and $t\notin\{h,h_0\}$ no allocated unit bundle of $E_{h,t}$ becomes unallocated, and $h_0$ is non-resented.
--
--   The paper requires $X_i\cap a_{i,j}=\emptyset$; the proof only uses that $j$ does not resent the maximizer $i$, which in a basic allocation follows from either disjointness. The weaker form is what the applications (U2, Lemma D.2, rule C3 of Lemma D.1) provide.
-- source:
--   arXiv:2606.18665v1, Lemma 4.6, p. 14; proof Appendix B

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph

set_option autoImplicit false

open Classical

namespace EFXMultigraph

/-- Lemma 4.6 (arXiv:2606.18665v1, p. 14). Let `X` be a basic partial allocation, `H, G, {h0}` a
partition of the agents and `p ∈ H` such that:
1. for every `j ∉ H` and `i = argmax_{ℓ ∈ H \ p} v_j(a_{j,ℓ})`, `a_{i,j}` is not allocated to `i` — generalized: it suffices that `X_i` is disjoint from `a_{i,j}` OR from `a_{j,i}` (the
   proof only uses that `j` does not resent the argmax `i`, which both forms imply for basic `X`);
2. `X_p = a_{p,h0}` and `p` resents nobody;
3. `h0` is not resented, and every path of the resent graph not including `h0` has length (at
   most) 1;
4. every agent of `N \ H` holds only one unit bundle.
Then after `Reduce Trees(X, h0)` the allocation is height-one; the agents of `H` hold their initial
bundles, and every non-resented `h ∈ H \ p` stays non-resented; for every `h ∈ H` and `t ∉ {h, h0}`
no allocated unit bundle in `E_{h,t}` becomes unallocated; `h0` remains non-resented. -/
theorem lemma_4_6g {n m : ℕ} (I : MultigraphInstance n m) (hI : I.Cancelable) (U : UnitBundles I)
    (X : Alloc n m) (hX : IsBasic U X) (H : Finset (Fin n)) (h0 : Fin n) (hh0 : h0 ∉ H)
    (p : Fin n) (hp : p ∈ H)
    (h1 : ∀ j, j ∉ H → (H.erase p).Nonempty → ∃ i ∈ H.erase p,
      (∀ l ∈ H.erase p, I.v j (U.a j l) ≤ I.v j (U.a j i)) ∧ (Disjoint (X i) (U.a i j) ∨ Disjoint (X i) (U.a j i)))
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
