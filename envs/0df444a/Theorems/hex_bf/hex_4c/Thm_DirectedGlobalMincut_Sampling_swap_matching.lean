-- Prove2me | Theorems.hex_bf.hex_4c.Thm_DirectedGlobalMincut_Sampling_swap_matching
-- name    : DirectedGlobalMincut.Sampling.swap_matching
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T07:22:56.986054+00:00
-- url     : https://prove2.me/theorems/bf4c707f-d5e6-43f3-839c-02f4227ab23e
-- title:
--   Two arborescences admit a perfect matching $f\in P_T(\sigma(f))$ (Figure 3)
-- statement:
--   Perfect swap matching between two arborescences.
--
--   Let $T$ and $R$ be spanning $r$-arborescences of a directed graph $G$. Consider the bipartite graph $H_{R,T}$ with the tree arcs $f\in T$ on one side and the arcs $e\in R$ on the other, where $f$ and $e$ are adjacent when $f\in P_T(e)$, i.e. $f$ lies on the undirected tree path of $T$ between the endpoints of $e$. Then $H_{R,T}$ has a perfect matching: there is a bijection $\sigma:T\to R$ with
--
--   $$f\in P_T(\sigma(f))\qquad\text{for every } f\in T .$$
--
--   The proof verifies Hall's condition. For $F\subseteq T$, deleting $F$ from $T$ leaves $|F|+1$ components. The arcs of $R$ whose tree paths meet $F$ are exactly the arcs of $R$ crossing between these components. Since $R$ is spanning, at least $|F|$ of them exist. Both sides have $n-1$ elements. Routing one unit $s_{\mathrm{head}(e)}\to y_e\to t_f$ along every matched pair $(f,e)$ gives the flow in Claim 4.2 for a vertex $\mathbf 1_R$ of the arborescence polytope.
--
--   **Formalization Note** The matching is an injective map $\sigma$ from tree arcs into arc identities, landing in $R$ and onto $R$.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Proof of Claim 4.2, pp. 7-8 and Figure 3: 'A perfect matching in H_{R,T} gives the desired flow' (Hall's condition: deleting F gives |F|+1 components, N(F) consists exactly of the crossing edges of R, so |N(F)| >= |F|); https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
namespace DirectedGlobalMincut.Sampling

theorem swap_matching {n m : ℕ} (G : Graph n m) (r : Fin n) (T R : Finset (Fin m))
    (hT : IsTree G r T) (hR : IsTree G r R) :
    ∃ σ : {f // f ∈ T} → Fin m, Function.Injective σ ∧
      (∀ f, σ f ∈ R ∧ f.1 ∈ pathEdges G T (σ f)) ∧ ∀ e ∈ R, ∃ f, σ f = e := by sorry

end DirectedGlobalMincut.Sampling
