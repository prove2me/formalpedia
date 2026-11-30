-- Prove2me | Theorems.hex_5a.hex_6e.Thm_DirectedGlobalMincut_Sampling_edmonds_weighted_packing
-- name    : DirectedGlobalMincut.Sampling.edmonds_weighted_packing
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T05:30:29.512418+00:00
-- url     : https://prove2.me/theorems/5a6e7124-19e1-4a4d-87e4-94a785df4873
-- title:
--   Edmonds' arborescence packing with arc multiplicities
-- statement:
--   Let $G=(V,E)$ be a finite directed multigraph with arc identities (parallel arcs and loops allowed), let $r\in V$ be a root, and give every arc $e$ a multiplicity $w_e\in\mathbb Z_{\ge0}$. Let $k\ge0$ be an integer. Suppose every rooted cut, that is, every nonempty $S\subseteq V$ with $r\notin S$, satisfies
--
--   $$w(\delta^-(S))=\sum_{e\in\delta^-(S)} w_e\ \ge\ k .$$
--
--   Then there are spanning out-arborescences $T_1,\dots,T_k$ of $G$ rooted at $r$ that together use every arc $e$ at most $w_e$ times:
--
--   $$\#\{\,i : e\in T_i\,\}\le w_e\qquad\text{for every } e\in E .$$
--
--   This is Edmonds' branching theorem applied to the multigraph with $w_e$ parallel copies of each arc. The paper uses it twice: on p. 3 it shows that $q=w/L$ dominates a point of the arborescence polytope $\mathcal A_r$ when $L$ is at most the rooted min-cut value, and in the proof of Lemma 2.2 it decomposes the multigraph $\mathbf 1_T+f$ into two arc-disjoint arborescences.
--
--   **Formalization Note** Arborescences are the published `IsTree` (spanning, rooted at $r$, every non-root vertex has exactly one entering tree arc, all vertices reachable from $r$). Cut weights use the arcs listed in `G.arcs`.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, proof of Theorem 1.1, p. 3 ("By Edmonds' packing theorem [Edm73], viewing weights as edge multiplicities gives λ edge-disjoint arborescences. Their average x ∈ A_r satisfies x_e ≤ w_e/λ"); also the proof of Lemma 2.2, p. 3; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts

namespace DirectedGlobalMincut.Sampling

theorem edmonds_weighted_packing {n m : ℕ} (G : Graph n m) (r : Fin n) (w : Fin m → ℕ) (k : ℕ)
    (hcut : ∀ S, IsRootedCut r S → k ≤ ∑ e ∈ G.enteringArcs S, w e) :
    ∃ A : Fin k → Finset (Fin m), (∀ s, IsTree G r (A s)) ∧
      ∀ e, (Finset.univ.filter (fun s => e ∈ A s)).card ≤ w e := by sorry

end DirectedGlobalMincut.Sampling
