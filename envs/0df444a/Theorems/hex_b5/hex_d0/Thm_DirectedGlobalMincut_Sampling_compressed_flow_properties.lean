-- Prove2me | Theorems.hex_b5.hex_d0.Thm_DirectedGlobalMincut_Sampling_compressed_flow_properties
-- name    : DirectedGlobalMincut.Sampling.compressed_flow_properties
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T07:32:17.232831+00:00
-- url     : https://prove2.me/theorems/b5d0788d-e58c-42e3-b381-add17a607d2e
-- title:
--   Feasible flows in $H'_T$ exist and project to $h\le q$, $h(E)=n-1$, $(\mathbf 1_T+h)(\delta^-(S))\ge2$
-- statement:
--   The fractional flow of Lemma 3.1, computed in the compressed network.
--
--   Let $G=(V,E)$ be a directed graph on $n$ vertices with root $r$, let $T$ be a spanning $r$-arborescence, and let $q\ge0$ dominate a point of the arborescence polytope $\mathcal A_r$. Let $H'_T$ be the compressed (heavy-light / segment-tree) auxiliary network with capacities $q$ on the source arcs $s_{\mathrm{head}(e)}\to y_e$, and for a flow $g$ on $H'_T$ write $h=g|_E$, $h_e=g(s_{\mathrm{head}(e)},y_e)$ (and $h_e=0$ if $\mathrm{head}(e)=r$). Then:
--
--   1. $H'_T$ has a feasible flow (respecting capacities and routing the demands);
--   2. every feasible flow $g$ on $H'_T$ satisfies
--      (a) $h\le q$,
--      (b) $h(E)=n-1$, and
--      (c) $(\mathbf 1_T+h)(\delta^-(S))\ge2$ for every non-empty $S\subseteq V$ with $r\notin S$.
--
--   This is the step of the proof of Lemma 3.1 where a single maximum-flow computation in the $\tilde O(m)$-size network $H'_T$ produces the fractional vector $h$ that is subsequently rounded.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Proof of Lemma 3.1, pp. 8-10, first paragraph: 'From Claim 4.2, since a feasible flow exists, we can compute such a flow g in H'_T that routes the demand d ... Let h = g|_E, such a flow h satisfies: (a) h <= q, (b) h(E) = n-1, (c) (1_T + h)(delta^-(S)) >= 2 by Claim 4.1'; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_7b.hex_d0.Def_DirectedGlobalMincut_Sampling_Compression
open Classical
namespace DirectedGlobalMincut.Sampling

theorem compressed_flow_properties {n m : ℕ} (G : Graph n m) (r : Fin n) (T : Finset (Fin m))
    (hT : IsTree G r T) (q : Fin m → ℝ) (hq : Dominates G r q) :
    (∃ g, FeasibleFlow (compressedNetwork G r T q) g) ∧
    ∀ g, FeasibleFlow (compressedNetwork G r T q) g →
      (∀ e, compressedProjection G r T g e ≤ q e) ∧
      ∑ e, compressedProjection G r T g e = ((n - 1 : ℕ) : ℝ) ∧
      ∀ S, IsRootedCut r S →
        2 ≤ cutWeight G (fun e => incidence T e + compressedProjection G r T g e) S := by sorry

end DirectedGlobalMincut.Sampling
