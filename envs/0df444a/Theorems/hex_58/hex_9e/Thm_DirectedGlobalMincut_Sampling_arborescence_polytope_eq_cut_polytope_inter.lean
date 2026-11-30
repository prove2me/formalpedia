-- Prove2me | Theorems.hex_58.hex_9e.Thm_DirectedGlobalMincut_Sampling_arborescence_polytope_eq_cut_polytope_inter
-- name    : DirectedGlobalMincut.Sampling.arborescence_polytope_eq_cut_polytope_inter
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T08:45:50.197953+00:00
-- url     : https://prove2.me/theorems/589ea16f-09aa-5621-a529-bb38860a8256
-- title:
--   $\mathcal A_r=P_T\cap\{h(\delta^-(S))\ge1\ \forall S\}$ for every arborescence $T$
-- statement:
--   The arborescence polytope is the part of the Lemma 3.1 polytope where every rooted cut carries weight at least $1$.
--
--   Let $G=(V,E)$ be a digraph with root $r$, let $T$ be any spanning $r$-arborescence, and let
--   $$P_T=\{h\ge0:\ h(E)=n-1,\ (\mathbf 1_T+h)(\delta^-(S))\ge2\ \text{ for every rooted cut } S\}$$
--   be the polytope of fractional solutions of Lemma 3.1 (b)–(c). Then
--   $$\mathcal A_r=P_T\cap\{h:\ h(\delta^-(S))\ge1\ \text{ for every rooted cut } S\}.$$
--
--   This makes the remark after Claim 4.1 precise. The fractional flow $h$ of Section 4 always lies in $P_T$; if it also satisfied $h(\delta^-(S))\ge1$ for every rooted cut, it would lie in $\mathcal A_r$. One could then sample $T'$ with $\mathbb E[\mathbf 1_{T'}]=h\le q$ directly, a stronger guarantee than Lemma 2.2. Figure 2 (`demand_flow_not_fractional_arborescence`) shows that the extra cut condition can fail, so the inclusion $\mathcal A_r\subseteq P_T$ is strict in general.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, p. 6, remark after Claim 4.1: 'If we were able to show that h(delta^-(S)) >= 1 for any non-empty root-excluding set S, we could use it to significantly strengthen Lemma 2.2 and obtain T' where E[1_{T'} | T] <= q'; with Lemma 3.1 (b)-(c) (p. 3): A_r is exactly the part of the Lemma 3.1 polytope P_T where every rooted cut has h-weight at least 1; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem arborescence_polytope_eq_cut_polytope_inter {n m : ℕ} (G : Graph n m) (r : Fin n)
    (T : Finset (Fin m)) (hT : IsTree G r T) (x : Fin m → ℝ) :
    x ∈ arborescencePolytope G r ↔
      ((∀ e, 0 ≤ x e) ∧ ∑ e, x e = (n : ℝ) - 1 ∧
        ∀ S, IsRootedCut r S → 2 ≤ cutWeight G (fun e => incidence T e + x e) S) ∧
      ∀ S, IsRootedCut r S → 1 ≤ ∑ e ∈ G.enteringArcs S, x e := by sorry

end DirectedGlobalMincut.Sampling
