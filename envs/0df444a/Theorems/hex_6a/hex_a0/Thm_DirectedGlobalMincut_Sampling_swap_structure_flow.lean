-- Prove2me | Theorems.hex_6a.hex_a0.Thm_DirectedGlobalMincut_Sampling_swap_structure_flow
-- name    : DirectedGlobalMincut.Sampling.swap_structure_flow
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:35:19.468076+00:00
-- url     : https://prove2.me/theorems/6aa03ce8-c131-5039-89fc-4c7759bce4a9
-- title:
--   Every swap structure $(R,\sigma)$ is the projection $g|_E=\mathbf 1_R$ of a demand flow on $H_T$
-- statement:
--   Every swap structure is the projection of an integral demand flow on $H_T$.
--
--   Let $T$ be a set of tree arcs and let $H_T$ be the warm-up flow network of Section 4.1 (with arbitrary capacities $q$). It has sources $s_v$ of demand $-1$ for $v\ne r$, edge nodes $y_e$, sinks $t_f$ of demand $+1$ for $f\in T$, arcs $s_{\mathrm{head}(e)}\to y_e$, and arcs $y_e\to t_f$ for $f\in P_T(e)$. Let $R$ be a set of arcs of $G$ such that
--
--   1. no arc of $R$ enters $r$, and every vertex $v\ne r$ is entered by exactly one arc of $R$;
--   2. there is a bijection $\sigma:T\to R$ with $f\in P_T(\sigma(f))$ for every $f\in T$.
--
--   Then there is a flow $g$ on $H_T$ that is nonnegative, supported on arcs of $H_T$, and satisfies the demand $d$, with projection
--   $$g|_E=\mathbf 1_R .$$
--
--   In the proof of Claim 4.2 this construction is applied to an $r$-arborescence $R$ and a perfect matching of $H_{R,T}$. The construction uses only the in-degree pattern of $R$ and the matching, so it applies to every such *swap structure*. Conversely, `demand_flow_swap_mixture` shows that every demand flow projects to a convex combination of swap structures, so the two statements together describe the projections of demand flows exactly. Figure 2 of the source shows that a swap structure need not be an arborescence.
--
--   **Formalization Note** Capacities are not imposed: `DemandFlow` requires nonnegativity, support on arcs of $H_T$, and the vertex demands. $P_T(e)$ is `pathEdges G T e`.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 4.3, proof of Claim 4.2, p. 7: 'Such a matching gives the desired flow g_R: for each matched pair (y_e, t_f), where e = (u, v), send one unit along s_v -> y_e -> t_f. This satisfies d and has projection 1_R'; stated for any arc set R with in-degree one at every non-root vertex (not only arborescences), the converse of the swap decomposition of demand flows; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_2d.hex_01.Def_DirectedGlobalMincut_Sampling_Flows

namespace DirectedGlobalMincut.Sampling

theorem swap_structure_flow {n m : ℕ} (G : Graph n m) (r : Fin n) (T R : Finset (Fin m))
    (q : Fin m → ℝ) (hsub : R ⊆ G.arcs) (hnr : ∀ a ∈ R, G.head a ≠ r)
    (hun : ∀ v, v ≠ r → ∃! a, a ∈ R ∧ G.head a = v)
    (σ : {f // f ∈ T} → Fin m) (hσ : Function.Injective σ)
    (hmem : ∀ f, σ f ∈ R ∧ f.1 ∈ pathEdges G T (σ f)) (hsurj : ∀ e ∈ R, ∃ f, σ f = e) :
    ∃ g, DemandFlow (warmNetwork G r T q) g ∧ warmProjection G r T g = incidence R := by sorry

end DirectedGlobalMincut.Sampling
