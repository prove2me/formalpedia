-- Prove2me | Theorems.hex_cb.hex_bd.Thm_DirectedGlobalMincut_Sampling_edmonds_disjoint_iff
-- name    : DirectedGlobalMincut.Sampling.edmonds_disjoint_iff
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:37:11.462142+00:00
-- url     : https://prove2.me/theorems/cbbd3cbf-ecc3-5cb0-bf77-7631a530c618
-- title:
--   Edmonds: $k$ arc-disjoint spanning $r$-arborescences iff every rooted cut has $\ge k$ entering arcs
-- statement:
--   Edmonds' arborescence packing theorem (unweighted form).
--
--   Let $G$ be a directed graph with root $r$ and let $k\ge0$. Then $G$ contains $k$ pairwise arc-disjoint spanning $r$-arborescences if and only if every rooted cut is entered by at least $k$ arcs:
--
--   $$\exists\,A_1,\dots,A_k\ \text{pairwise disjoint spanning } r\text{-arborescences}\iff\forall S\ne\emptyset,\ r\notin S:\ |\delta^{\mathrm{in}}_G(S)|\ge k .$$
--
--   In the source, this theorem converts the rooted minimum cut value $\lambda$ into $\lambda$ disjoint arborescences, whose average is a point of $\mathcal A_r$ dominated by $w/\lambda$. With $k=2$, applied to the multigraph $G'$ with multiplicities $\mathbf 1_T+f$ in Section 3, it guarantees that Theorem 3.2 [Tar76] has two disjoint arborescences to find.
-- source:
--   Fleischmann, Li, Saranurak, Wang, Directed Global Minimum Cut in Almost-Linear Time, STOC 2027 submission #504, Section 2 (proof of Theorem 1.1, 'By Edmonds' packing theorem [Edm73] ... lambda edge-disjoint arborescences') and Section 3 (Theorem 3.2 [Tar76] needs two edge-disjoint r-arborescences, guaranteed when every rooted cut has >= 2 entering edges), pp. 3-4; unweighted iff form of Edmonds' branching theorem; https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/504.pdf

import Mathlib
import Definitions.hex_d8.hex_88.Def_DirectedGlobalMincut_Sampling_Cuts
open Classical

namespace DirectedGlobalMincut.Sampling

theorem edmonds_disjoint_iff {n m : ℕ} (G : Graph n m) (r : Fin n) (k : ℕ) :
    (∃ A : Fin k → Finset (Fin m), (∀ s, IsTree G r (A s)) ∧
      ∀ s t, s ≠ t → Disjoint (A s) (A t)) ↔
    ∀ S, IsRootedCut r S → k ≤ (G.enteringArcs S).card := by sorry

end DirectedGlobalMincut.Sampling
