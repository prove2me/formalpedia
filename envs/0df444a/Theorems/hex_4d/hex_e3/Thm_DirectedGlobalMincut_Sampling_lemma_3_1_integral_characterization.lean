-- Prove2me | Theorems.hex_4d.hex_e3.Thm_DirectedGlobalMincut_Sampling_lemma_3_1_integral_characterization
-- name    : DirectedGlobalMincut.Sampling.lemma_3_1_integral_characterization
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T23:02:49.869555+00:00
-- url     : https://prove2.me/theorems/4de326fe-8b55-537b-ab8a-6386aa45dc50
-- title:
--   Lemma 3.1 (b)–(c) for integral $f$ characterize swap structures: $f=\mathbf 1_R$
-- statement:
--   The integral outputs of Lemma 3.1 are exactly the swap structures.
--
--   Let $T$ be a spanning $r$-arborescence of a directed graph $G$ on $n$ vertices, and let $f:E\to\mathbb Z_{\ge0}$ satisfy the two conditions of Lemma 3.1:
--
--   1. $f(E)=n-1$, and
--   2. $(\mathbf 1_T+f)(\delta^-(S))\ge2$ for every rooted cut $S$.
--
--   Then $f=\mathbf 1_R$ for a set $R$ of arcs of $G$ such that no arc of $R$ enters $r$, every vertex $v\ne r$ is entered by exactly one arc of $R$, and there is a bijection $\sigma:T\to R$ with $f\in P_T(\sigma(f))$ for every $f\in T$. Here $P_T(e)$ is the tree path between the endpoints of $e$.
--
--   Conversely, every such swap structure satisfies conditions 1 and 2 (`swap_structure_decomposition`). So for integral $f$, conditions (b) and (c) of Lemma 3.1 say precisely that $f$ is the incidence vector of a set of arcs that can replace the tree arcs one-for-one along their fundamental paths. In particular, the output of Lemma 3.1 always has this form, whichever algorithm produces it.
--
--   **Formalization Note** $P_T(e)$ is `pathEdges G T e`; condition 2 is stated with natural-number weights, as in `two_arborescence_decomposition`.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Lemma 3.1 (b)-(c), p. 3, and Section 4.3 (Hall's condition, p. 7): an integral f with f(E) = n-1 and (1_T + f)(delta^-(S)) >= 2 for every rooted cut S is the incidence vector of an arc set R with in-degree one at every non-root vertex that admits a perfect swap matching with T (converse of swap_structure_decomposition); https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem lemma_3_1_integral_characterization {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (f : Fin m → ℕ) (hfE : ∑ e, f e = n - 1)
    (hcut : ∀ S, IsRootedCut r S →
      2 ≤ ∑ e ∈ G.enteringArcs S, ((if e ∈ T then 1 else 0) + f e)) :
    ∃ (R : Finset (Fin m)) (σ : {f // f ∈ T} → Fin m), R ⊆ G.arcs ∧ (∀ a ∈ R, G.head a ≠ r) ∧
      (∀ v, v ≠ r → ∃! a, a ∈ R ∧ G.head a = v) ∧ Function.Injective σ ∧
      (∀ g, σ g ∈ R ∧ g.1 ∈ pathEdges G T (σ g)) ∧ (∀ e ∈ R, ∃ g, σ g = e) ∧
      ∀ e, f e = if e ∈ R then 1 else 0 := by sorry

end DirectedGlobalMincut.Sampling
