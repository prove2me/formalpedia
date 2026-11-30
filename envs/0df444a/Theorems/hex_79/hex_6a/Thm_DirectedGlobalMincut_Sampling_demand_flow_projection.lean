-- Prove2me | Theorems.hex_79.hex_6a.Thm_DirectedGlobalMincut_Sampling_demand_flow_projection
-- name    : DirectedGlobalMincut.Sampling.demand_flow_projection
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:36:25.021883+00:00
-- url     : https://prove2.me/theorems/796af06f-f626-51f3-b46f-a3135f1bd277
-- title:
--   A demand flow in $H_T$ projects to $h\ge 0$ with unit in-degrees, $h(E)=n-1$, and $h\le q$
-- statement:
--   Projections of demand-satisfying flows in $H_T$ are fractional in-degree-one vectors.
--
--   Let $g_0$ be a flow in the auxiliary network $H_T$ of Section 4.1 that routes the demand $d$: $-1$ at every source $s_v$ ($v\ne r$), $0$ at every edge node $y_e$, and $+1$ at every tree-edge sink $t_f$. Let $h=g_0|_E$ be its projection, $h(e)=g_0(s_{\mathrm{head}(e)},y_e)$, with $h(e)=0$ when $\mathrm{head}(e)=r$. Then:
--
--   1. $h\ge0$;
--   2. every non-root vertex has fractional in-degree one:
--   $$h(\delta^-(\{v\}))=\sum_{e\in E,\ \mathrm{head}(e)=v}h(e)=1\qquad(v\ne r);$$
--   3. the total value is $h(E)=n-1$;
--   4. if $q\ge0$ and $g_0$ also respects the capacities $q(e)$ on the arcs $a_e=(s_{\mathrm{head}(e)},y_e)$, then $h\le q$.
--
--   Items 3 and 4 are the fractional versions of Lemma 3.1(b) and (a) from Section 4.2. Item 2 is the identity $h(V\times S)=|S|$ used in the proof of Claim 4.1. No assumption on $T$ is needed.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 4.2, p. 6: 'h clearly satisfies h <= q due to the edge capacity constraints, which gives a fractional variant of Lemma 3.1(a). Second, since g_0 in H_T satisfies d with positive demand n-1, we have h(E) = n-1 which gives Lemma 3.1(b)' and proof of Claim 4.1: 'the flow into each non-root vertex is 1 under h'; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_2d.hex_01.Def_DirectedGlobalMincut_Sampling_Flows
open Classical
namespace DirectedGlobalMincut.Sampling

theorem demand_flow_projection {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (q : Fin m → ℝ) (g : (WarmNode r T × WarmNode r T) → ℝ)
    (hg : DemandFlow (warmNetwork G r T q) g) :
    (∀ e, 0 ≤ warmProjection G r T g e) ∧
    (∀ v, v ≠ r → ∑ e ∈ G.arcs.filter (fun e => G.head e = v), warmProjection G r T g e = 1) ∧
    ∑ e, warmProjection G r T g e = ((n - 1 : ℕ) : ℝ) ∧
    ((∀ e, 0 ≤ q e) → FeasibleFlow (warmNetwork G r T q) g →
      ∀ e, warmProjection G r T g e ≤ q e) := by sorry

end DirectedGlobalMincut.Sampling
