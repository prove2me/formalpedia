-- Prove2me | Theorems.hex_90.hex_56.Thm_EFXMultigraph_lemma_4_3g
-- name    : EFXMultigraph.lemma_4_3g
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T06:55:41.453157+00:00
-- url     : https://prove2.me/theorems/90565abe-5813-5eb2-a20f-128c2d200b36
-- title:
--   Lemma 4.3 (generalized first hypothesis): Reduce Trees keeps $H$ fixed
-- statement:
--   This is Lemma 4.3 of the paper with its first hypothesis slightly weakened.
--
--   Let $X$ be a basic partial allocation (Definition 2.10), let $H$, $G$, $\{h_0\}$ partition the agents and let $p\in H$. Assume
--
--   1. for every agent $r\notin H$, if $H\setminus\{p\}\neq\emptyset$, some maximizer $i\in\arg\max_{\ell\in H\setminus\{p\}} v_r(a_{r,\ell})$ satisfies $X_i\cap a_{i,r}=\emptyset$ **or** $X_i\cap a_{r,i}=\emptyset$;
--   2. $X_p\in\{a_{p,h_0}, b_{h_0,p}\}$ and $p$ resents nobody;
--   3. $h_0$ is non-resented;
--   4. every agent outside $H$ holds exactly one unit bundle.
--
--   Then $\mathrm{Reduce\ Trees}(X,h_0)$ (Algorithm 3) has a terminating execution, every partial execution has at most $n$ iterations, and every complete execution ends in an allocation $X'$ with $X'_h=X_h$ for all $h\in H$, every agent outside $H$ holding exactly one unit bundle, and $h_0$ non-resented.
--
--   The paper requires $X_i\cap a_{i,r}=\emptyset$. Its proof only uses that $r$ does not resent the maximizer $i$, which in a basic allocation follows from either disjointness; the weaker form is what the applications (update rule U2, Lemma D.2, rule C3 of Lemma D.1), where an agent of $H$ holds several unit bundles, actually provide.
-- source:
--   arXiv:2606.18665v1 (Afshinmehr et al., EFX Allocations Exist on Multi-Graphs), Lemma 4.3, pp. 13-14; proof Appendix B, pp. 34-36

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph

set_option autoImplicit false

open Classical

namespace EFXMultigraph

/-- Lemma 4.3 (arXiv:2606.18665v1, pp. 13–14). Let `X` be a basic partial allocation, `H, G, {h0}` a
partition of the agents (`G` is the rest) and `p ∈ H` such that:
1. for every `r ∉ H` and `i = argmax_{ℓ ∈ H \ p} v_r(a_{r,ℓ})`, `a_{i,r}` is not allocated to `i` — generalized: it suffices that `X_i` is disjoint from `a_{i,r}` OR from `a_{r,i}` (the
   proof only uses that `r` does not resent the argmax `i`, which both forms imply for basic `X`);
2. `p`'s bundle is a unit bundle in `E_{p,h0}` and `p` resents nobody;
3. `h0` is non-resented;
4. every agent of `N \ H` holds only one unit bundle.
Then `Reduce Trees(X, h0)` terminates after at most `n` iterations of the while loop, and at the
end the agents in `H` hold their initial bundles, every agent of `N \ H` holds exactly one unit
bundle, and `h0` is non-resented. -/
theorem lemma_4_3g {n m : ℕ} (I : MultigraphInstance n m) (hI : I.Cancelable) (U : UnitBundles I)
    (X : Alloc n m) (hX : IsBasic U X) (H : Finset (Fin n)) (h0 : Fin n) (hh0 : h0 ∉ H)
    (p : Fin n) (hp : p ∈ H)
    (h1 : ∀ r, r ∉ H → (H.erase p).Nonempty → ∃ i ∈ H.erase p,
      (∀ l ∈ H.erase p, I.v r (U.a r l) ≤ I.v r (U.a r i)) ∧ (Disjoint (X i) (U.a i r) ∨ Disjoint (X i) (U.a r i)))
    (h2 : (X p = U.a p h0 ∨ X p = U.b h0 p) ∧ ∀ y, ¬ Resents U X p y)
    (h3 : ¬ IsResented U X h0)
    (h4 : ∀ x, x ∉ H → HoldsExactlyOneUnit U X x) :
    (∃ X' len, ReduceTreesRun U X h0 X' len) ∧
    (∀ len Xs roots, ReduceTreesPrefix U X h0 len Xs roots → len ≤ n) ∧
    ∀ X' len, ReduceTreesRun U X h0 X' len →
      (∀ h ∈ H, X' h = X h) ∧ (∀ x, x ∉ H → HoldsExactlyOneUnit U X' x) ∧
        ¬ IsResented U X' h0 := by sorry

end EFXMultigraph
