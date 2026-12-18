-- Prove2me | Theorems.hex_c7.hex_a0.Thm_EFXMultigraph_lemma_4_3
-- name    : EFXMultigraph.lemma_4_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T20:59:07.55448+00:00
-- url     : https://prove2.me/theorems/c7a0e406-df97-5765-9d2f-8648c412a5d8
-- title:
--   Lemma 4.3 — Reduce Trees(X, h0) stops within n iterations, keeps H's bundles and h0 non-resented
-- statement:
--   Lemma 4.3 (arXiv:2606.18665v1, p. 13). Let $X$ be a basic partial allocation, $H,G,\{h_0\}$ a partition of the agents and $p\in H$ such that (1) for every $r\notin H$ and $i=\arg\max_{\ell\in H\setminus p}v_r(a_{r,\ell})$, $a_{i,r}$ is not allocated to $i$; (2) $p$'s bundle is a unit bundle in $E_{p,h_0}$ and $p$ resents nobody; (3) $h_0$ is non-resented; (4) every agent of $N\setminus H$ holds only one unit bundle. Then Reduce Trees$(X,h_0)$ terminates after at most $n$ iterations of its while loop, and at the end the agents of $H$ hold their initial bundles, every agent of $N\setminus H$ holds exactly one unit bundle, and $h_0$ is non-resented.
--
--   Differences from the source:
--   - reading: Choose(i): the most valuable unallocated unit bundle for agent i (Def. 2.13) → IsChoose: a most valuable unallocated bundle among the unit bundles a_{i,j}, b_{j,i} (j ≠ i) that agent i may hold (Def. 2.4); ∅ if there is none (only possible for n = 1); reason: the proof of Lemma 2.14 (Cases 1-3, p. 10) and of Observation E.3 use exactly these bundles; a non-incident unit bundle (value v_i(∅)) would break the orientation
--   - reading: the procedure's tie-breaking is unspecified (argmax / argmin / which good is moved) → the procedure is a transition relation and the conclusion holds for every resolution of the ties; reason: the source's arguments do not depend on how ties are broken
--   - reading: agent holds (exactly / at most) one unit bundle → HoldsExactlyOneUnit: X_x = a_{x,j} or X_x = b_{j,x} for some j ≠ x; HoldsAtMostOneUnit: additionally X_x = ∅ allowed; reason: Definition 2.4 lists the unit bundles an agent may hold; an agent's bundle consists of whole unit bundles
--   - reading: for i = argmax_{ℓ∈H\p} v_r(a_{r,ℓ}), a_{i,r} is not allocated to i; p's bundle is a unit bundle in E_{p,h0} → for some maximizer i over H \ {p} (if nonempty), X_i ∩ a_{i,r} = ∅; X_p = a_{p,h0} or X_p = b_{h0,p}; reason: the argmax is not unique in general and the proof (invariant 2, p. 35) uses one maximizer; a_{p,h0} and b_{h0,p} are the unit bundles of E_{p,h0} agent p may hold (Def. 2.4)
-- source:
--   arXiv:2606.18665v1, Lemma 4.3, p. 13 (PDF 13)

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph

set_option autoImplicit false

open Classical

namespace EFXMultigraph

/-- Lemma 4.3 (arXiv:2606.18665v1, pp. 13–14). Let `X` be a basic partial allocation, `H, G, {h0}` a
partition of the agents (`G` is the rest) and `p ∈ H` such that:
1. for every `r ∉ H` and `i = argmax_{ℓ ∈ H \ p} v_r(a_{r,ℓ})`, `a_{i,r}` is not allocated to `i`;
2. `p`'s bundle is a unit bundle in `E_{p,h0}` and `p` resents nobody;
3. `h0` is non-resented;
4. every agent of `N \ H` holds only one unit bundle.
Then `Reduce Trees(X, h0)` terminates after at most `n` iterations of the while loop, and at the
end the agents in `H` hold their initial bundles, every agent of `N \ H` holds exactly one unit
bundle, and `h0` is non-resented. -/
theorem lemma_4_3 {n m : ℕ} (I : MultigraphInstance n m) (hI : I.Cancelable) (U : UnitBundles I)
    (X : Alloc n m) (hX : IsBasic U X) (H : Finset (Fin n)) (h0 : Fin n) (hh0 : h0 ∉ H)
    (p : Fin n) (hp : p ∈ H)
    (h1 : ∀ r, r ∉ H → (H.erase p).Nonempty → ∃ i ∈ H.erase p,
      (∀ l ∈ H.erase p, I.v r (U.a r l) ≤ I.v r (U.a r i)) ∧ Disjoint (X i) (U.a i r))
    (h2 : (X p = U.a p h0 ∨ X p = U.b h0 p) ∧ ∀ y, ¬ Resents U X p y)
    (h3 : ¬ IsResented U X h0)
    (h4 : ∀ x, x ∉ H → HoldsExactlyOneUnit U X x) :
    (∃ X' len, ReduceTreesRun U X h0 X' len) ∧
    (∀ len Xs roots, ReduceTreesPrefix U X h0 len Xs roots → len ≤ n) ∧
    ∀ X' len, ReduceTreesRun U X h0 X' len →
      (∀ h ∈ H, X' h = X h) ∧ (∀ x, x ∉ H → HoldsExactlyOneUnit U X' x) ∧
        ¬ IsResented U X' h0 := by sorry

end EFXMultigraph
